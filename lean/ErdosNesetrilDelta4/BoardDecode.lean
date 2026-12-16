module

public import ErdosNesetrilDelta4.BoardColumns

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree.Root.Packing

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {r : ℕ} {p : Root V r} (u : Packing p)
  {S : Kind} {x y : V} {c d : Column}

noncomputable def block (S : Kind) : Finset V := if S = ∅ then u.spare else p.group S

lemma within (S : Kind) : u.block S ⊆ p.group S := by
  unfold block
  split
  · subst S
    exact u.empty
  exact Subset.rfl

lemma number (S : Kind) (k : ℕ) : (S,k) ∈ p.data.slots ↔ k < (u.block S).card := by
  rw [Board.slot]
  constructor
  · rintro (⟨_,hs,rfl⟩|⟨i,rfl,hk⟩|⟨rfl,hk⟩)
    · have hn := ((p.double_iff S).mp hs).2
      have ne : S ≠ ∅ := by
        have h := ((p.double_iff S).mp hs).1
        rintro rfl
        simp at h
      rw [block,ite_eq_right ne]
      exact card_pos.mpr hn
    · rw [block,ite_eq_right (singleton_ne_empty _)]
      have := p.row_sum i
      unfold Board.left at hk
      omega
    rw [block,ite_eq_left rfl,u.size]
    exact hk
  intro hk
  by_cases he : S = ∅
  · subst S
    rw [block,ite_eq_left rfl,u.size] at hk
    exact .inr (.inr ⟨rfl,hk⟩)
  rw [block,ite_eq_right he] at hk
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le k |>.trans_lt hk)
  obtain ⟨ho,hm⟩ := p.group_mem.mp hz
  have hs : S.card ≤ 2 := hm ▸ p.mask_size ho.1
  have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with hc|hc
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    have := p.row_sum i
    exact .inr (.inl ⟨i,rfl,by unfold Board.left; omega⟩)
  have hd := (p.double_iff S).mpr ⟨hc,z,hz⟩
  rw [p.unique hd] at hk
  exact .inl ⟨hc,hd,by omega⟩

noncomputable def order (S : Kind) : Fin (u.block S).card ≃ u.block S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (u.block S))).symm

noncomputable def readCol (c : Column) : V :=
  if h : c.2 < (u.block c.1).card then (u.order c.1 ⟨c.2,h⟩).val else p.v

lemma at_col (hc : c ∈ p.data.slots) : p.Outer (u.readCol c) ∧ p.mask (u.readCol c) = c.1 := by
  have hn := (u.number c.1 c.2).mp hc
  rw [readCol,dite_eq_left hn]
  exact p.group_mem.mp (u.within _ (Subtype.property _))

lemma col_unique (hc : c ∈ p.data.slots) (hd : d ∈ p.data.slots)
    (he : u.readCol c = u.readCol d) : c = d := by
  have hs : c.1 = d.1 := (u.at_col hc).2.symm.trans
    ((congrArg p.mask he).trans (u.at_col hd).2)
  obtain ⟨S,k⟩ := c
  obtain ⟨T,l⟩ := d
  change S = T at hs
  subst T
  have hk := (u.number S k).mp hc
  have hl := (u.number S l).mp hd
  simp only [readCol,dite_eq_left hk,dite_eq_left hl] at he
  exact Prod.ext rfl (congrArg Fin.val ((u.order S).injective (Subtype.ext he)))

lemma find_col (hx : p.Outer x) (he : p.mask x = ∅ → x ∈ p.loose) :
    ∃ c ∈ p.data.slots, u.readCol c = x := by
  have hm : x ∈ u.block (p.mask x) := by
    unfold block
    split
    · exact u.covers (he (by assumption))
    exact p.group_mem.mpr ⟨hx,rfl⟩
  obtain ⟨k,hk⟩ := (u.order _).surjective ⟨x,hm⟩
  refine ⟨(p.mask x,k.val),(u.number _ _).mpr k.isLt,?_⟩
  simp only [readCol,dite_eq_left k.isLt]
  exact congrArg Subtype.val hk

noncomputable def unpack : Coord → V
  | none => p.v
  | some (.inl i) => p.t i
  | some (.inr z) => u.readCol z

def used (p : Root V r) : Coord → Prop
  | none => True
  | some (.inl _) => True
  | some (.inr z) => z ∈ p.data.slots

lemma separate {a b : Coord} (ha : used p a) (hb : used p b)
    (he : u.unpack a = u.unpack b) : a = b := by
  rcases a with _|(i|c) <;> rcases b with _|(j|d)
  · rfl
  · exact (p.different _ he.symm).elim
  · exact ((u.at_col hb).1.1 he.symm).elim
  · exact (p.different _ he).elim
  · exact congrArg (fun k : Row => some (Sum.inl k)) (p.mono he)
  · have eq : p.t i = u.readCol d := he
    exact ((u.at_col hb).1.2 (eq ▸ p.at_root i)).elim
  · exact ((u.at_col ha).1.1 he).elim
  · have eq : u.readCol c = p.t j := he
    exact ((u.at_col ha).1.2 (eq.symm ▸ p.at_root j)).elim
  · exact congrArg (fun z : Column => some (Sum.inr z)) (u.col_unique ha hb he)

noncomputable def view : View V r where
  M := p.M
  f := fun n => u.unpack (Function.invFun code n)
  live := fun n => ∃ a, used p a ∧ code a = n
  inj := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ he
    rw [Function.leftInverse_invFun code_inj a,Function.leftInverse_invFun code_inj b] at he
    exact congrArg code (u.separate ha hb he)

lemma decode (a : Coord) : u.view.f (code a) = u.unpack a :=
  congrArg u.unpack (Function.leftInverse_invFun code_inj a)

lemma center : u.view.f 0 = p.v := u.decode none
lemma row_val (i : Row) : u.view.f (row i) = p.t i := u.decode (some (.inl i))
lemma col_val (c : Column) : u.view.f (col c) = u.readCol c := u.decode (some (.inr c))

lemma root_live : u.view.live 0 := ⟨none,trivial,rfl⟩
lemma row_live (i : Row) : u.view.live (row i) := ⟨some (.inl i),trivial,rfl⟩
lemma col_live (hc : c ∈ p.data.slots) : u.view.live (col c) := ⟨some (.inr c),hc,rfl⟩

lemma known : u.view.Holds p.data.spokes := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := (p.data.mem_spokes _).mp he
  refine ⟨u.root_live,u.row_live i,?_⟩
  change u.view.f (row i) ∈ p.M.R (u.view.f 0)
  rw [u.row_val,u.center]
  exact (p.marked i).mpr hi

lemma inner (e : Edge) (he : e ∈ p.data.near) : u.view.Present e := by
  obtain ⟨z,hz,i,hi,rfl⟩ := (p.data.mem_near _).mp he
  refine ⟨u.row_live i,u.col_live hz,?_⟩
  change u.view.f (col z) ∈ p.M.A (u.view.f (row i))
  rw [u.col_val,u.row_val,← p.has,(u.at_col hz).2]
  exact hi

lemma ready : u.view.Fits (build p.data.base) u.view.M.A := by
  apply View.build_ok p.M.rev
  intro e he
  rcases List.mem_append.mp he with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      refine ⟨u.root_live,u.row_live i,?_⟩
      change u.view.f (row i) ∈ p.M.A (u.view.f 0)
      rw [u.row_val,u.center]
      exact p.at_root i
    split at h
    · rename_i hb
      obtain rfl := List.mem_singleton.mp h
      refine ⟨u.row_live 2,u.row_live 3,?_⟩
      change u.view.f (row 3) ∈ p.M.A (u.view.f (row 2))
      rw [u.row_val,u.row_val]
      exact of_decide_eq_true hb
    contradiction
  exact u.inner _ h

end ErdosNesetrilDelta4.Appendix.Tree.Root.Packing
