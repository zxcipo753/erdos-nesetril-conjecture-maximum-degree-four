module

public import ErdosNesetrilDelta4.Board

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree

open Finset
open scoped Classical

structure Root (V : Type*) [DecidableEq V] (r : ℕ) where
  M : Model V r
  v : V
  t : Row → V
  mono : Function.Injective t
  onto : ∀ x, x ∈ M.A v ↔ ∃ i, t i = x
  marked : ∀ i, t i ∈ M.R v ↔ i.val < r
  full : ∀ i, (M.A (t i)).card = 4
  low : 2 ≤ r
  high : r ≤ 4

variable {V : Type*} [DecidableEq V] {r : ℕ}

theorem make_root (M : Model V r) (v : V) (hr : (M.R v).card = r)
    (hc : (M.A v).card = 4) (ht : ∀ x ∈ M.A v, (M.A x).card = 4)
    (lo : 2 ≤ r) (hi : r ≤ 4) : Nonempty (Root V r) := by
  let I := univ.filter fun i : Row => i.val < r
  have ic : I.card = r := by
    have he : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases he with rfl|rfl|rfl <;> decide
  have sr : M.R v ⊆ M.A v := fun _ hx => M.sub hx
  let J := (univ : Finset Row) \ I
  let S := M.A v \ M.R v
  let f : I ≃ M.R v := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,ic,hr])
  let g : J ≃ S := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe,J,S,card_sdiff_of_subset sr,card_sdiff_of_subset (subset_univ I),
      card_univ,Fintype.card_fin,ic,hc,hr,Row])
  let t := fun i : Row => if h : i ∈ I then (f ⟨i,h⟩).val else
    (g ⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩).val
  have red (i : Row) : t i ∈ M.R v ↔ i ∈ I := by
    unfold t
    split
    · rename_i h
      exact iff_of_true (f ⟨i,h⟩).property h
    rename_i h
    exact iff_of_false (mem_sdiff.mp (g ⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩).property).2 h
  have inside (i : Row) : t i ∈ M.A v := by
    unfold t
    split
    · exact sr (Subtype.property _)
    exact (mem_sdiff.mp (Subtype.property _)).1
  refine ⟨M,v,t,?_,?_,fun i => (red i).trans (mem_filter_univ _),
    fun i => ht _ (inside i),lo,hi⟩
  · intro i j eq
    have h : i ∈ I ↔ j ∈ I := by rw [← red,← red,eq]
    by_cases hm : i ∈ I
    · simp only [t,dite_eq_left hm,dite_eq_left (h.mp hm)] at eq
      exact congrArg Subtype.val (f.injective (Subtype.ext eq))
    simp only [t,dite_eq_right hm,dite_eq_right (mt h.mpr hm)] at eq
    exact congrArg Subtype.val (g.injective (Subtype.ext eq))
  intro x
  constructor
  · intro hx
    by_cases hm : x ∈ M.R v
    · obtain ⟨i,hi⟩ := f.surjective ⟨x,hm⟩
      exact ⟨i.val,(dite_eq_left i.property).trans (congrArg Subtype.val hi)⟩
    obtain ⟨i,hi⟩ := g.surjective ⟨x,mem_sdiff.mpr ⟨hx,hm⟩⟩
    exact ⟨i.val,(dite_eq_right (mem_sdiff.mp i.property).2).trans (congrArg Subtype.val hi)⟩
  rintro ⟨i,rfl⟩
  exact inside i

namespace Root

variable (p : Root V r) {x y : V} {i j : Row}

lemma at_root (i : Row) : p.t i ∈ p.M.A p.v := (p.onto _).mpr ⟨i,rfl⟩
lemma different (i : Row) : p.t i ≠ p.v := fun he => p.M.loop p.v (he ▸ p.at_root i)

lemma chord_only (h : p.t j ∈ p.M.A (p.t i)) :
    r = 2 ∧ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := by
  have hi : ¬ i.val < r := fun k => p.M.clean ((p.marked i).mpr k) (p.at_root j) h
  have hj : ¬ j.val < r := fun k => p.M.clean ((p.marked j).mpr k) (p.at_root i) (p.M.rev h)
  have hn : i ≠ j := by rintro rfl; exact p.M.loop _ h
  have := p.low
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

def mask (x : V) : Kind := univ.filter fun i => x ∈ p.M.A (p.t i)
lemma has (i : Row) (x : V) : i ∈ p.mask x ↔ x ∈ p.M.A (p.t i) := mem_filter_univ _

lemma mask_size (hx : x ≠ p.v) : (p.mask x).card ≤ 2 := by
  refine le_trans ?_ (p.M.two hx)
  apply card_le_card_of_injOn p.t
  · exact fun i hi => mem_inter.mpr ⟨p.M.rev ((p.has i x).mp hi),p.at_root i⟩
  exact p.mono.injOn

def Outer (x : V) : Prop := x ≠ p.v ∧ x ∉ p.M.A p.v

lemma common_unique (h : i ≠ j) (hx : x ≠ p.v) (hy : y ≠ p.v)
    (hix : i ∈ p.mask x) (hjx : j ∈ p.mask x)
    (hiy : i ∈ p.mask y) (hjy : j ∈ p.mask y) : x = y := by
  by_contra hn
  have sub : {p.v,x,y} ⊆ p.M.A (p.t i) ∩ p.M.A (p.t j) := by
    apply insert_subset (mem_inter.mpr ⟨p.M.rev (p.at_root i),p.M.rev (p.at_root j)⟩)
    apply insert_subset (mem_inter.mpr ⟨(p.has i x).mp hix,(p.has j x).mp hjx⟩)
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(p.has i y).mp hiy,(p.has j y).mp hjy⟩)
  have hc := (card_le_card sub).trans (p.M.two (p.mono.ne h))
  rw [card_insert_of_notMem (by simp [hx.symm,hy.symm]),card_pair hn] at hc
  omega

variable [Fintype V]

noncomputable def group (S : Kind) := univ.filter fun x => p.Outer x ∧ p.mask x = S
lemma group_mem {S : Kind} : x ∈ p.group S ↔ p.Outer x ∧ p.mask x = S := mem_filter_univ _

noncomputable def data : Board :=
  ⟨r,decide (p.t 3 ∈ p.M.A (p.t 2)),pairs.toFinset.filter fun S => (p.group S).Nonempty⟩

lemma double_iff (S : Kind) :
    S ∈ p.data.doubles ↔ S.card = 2 ∧ (p.group S).Nonempty := by
  simp only [data,mem_filter,List.mem_toFinset,in_pairs]

lemma unique {S : Kind} (hs : S ∈ p.data.doubles) : (p.group S).card = 1 := by
  obtain ⟨hc,hne⟩ := (p.double_iff S).mp hs
  apply le_antisymm _ (card_pos.mpr hne)
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp (show 1 < S.card by omega)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := p.group_mem.mp hx
  obtain ⟨hy,hy'⟩ := p.group_mem.mp hy
  exact p.common_unique hn hx.1 hy.1 (hx'.symm ▸ hi) (hx'.symm ▸ hj)
    (hy'.symm ▸ hi) (hy'.symm ▸ hj)

lemma occupied (i : Row) :
    (p.M.A (p.t i) ∩ p.M.A p.v).card = p.data.chordAt i := by
  let S := p.M.A (p.t i) ∩ p.M.A p.v
  have shape (x : V) (hx : x ∈ S) :
      (i = 2 ∧ p.t 3 = x) ∨ (i = 3 ∧ p.t 2 = x) := by
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨j,rfl⟩ := (p.onto _).mp hb
    rcases (p.chord_only ha).2 with ⟨hi,rfl⟩|⟨hi,rfl⟩
    · exact .inl ⟨hi,rfl⟩
    exact .inr ⟨hi,rfl⟩
  have one : S.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    have := shape _ hx
    have := shape _ hy
    grind
  change S.card = _
  simp only [data,Board.chordAt,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    apply le_antisymm one
    apply card_pos.mpr
    have hi : i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
    rcases hi with rfl|rfl
    · exact ⟨_,mem_inter.mpr ⟨h.1,p.at_root 3⟩⟩
    exact ⟨_,mem_inter.mpr ⟨p.M.rev h.1,p.at_root 2⟩⟩
  rename_i h
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have ha := (mem_inter.mp hx).1
  rcases shape _ hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h ⟨ha,by decide⟩
  exact h ⟨p.M.rev ha,by decide⟩

end Root
end ErdosNesetrilDelta4.Appendix.Tree
