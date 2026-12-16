module

public import ErdosNesetrilDelta4.BoardRows

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree.Root

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {r : ℕ} (p : Root V r) {x y : V}

noncomputable def paired (i : Row) := (p.data.doubles.filter (i ∈ ·)).biUnion p.group

lemma paired_card (i : Row) : (p.paired i).card = p.data.uses i := by
  have hd : (↑(p.data.doubles.filter (i ∈ ·)) : Set Kind).PairwiseDisjoint p.group := by
    intro S _ T _ hn
    exact disjoint_left.mpr fun _ hx hy =>
      hn ((p.group_mem.mp hx).2.symm.trans (p.group_mem.mp hy).2)
  rw [paired,card_biUnion hd,sum_congr rfl (fun S h => p.unique (mem_filter.mp h).1),
    sum_const,smul_eq_mul,mul_one]
  rfl

lemma row_sum (i : Row) :
    (p.group {i}).card + p.data.uses i + p.data.chordAt i = 3 := by
  let B := (p.M.A (p.t i)).erase p.v
  have hb : B.card + 1 = 4 := (card_erase_add_one (p.M.rev (p.at_root i))).trans (p.full i)
  have hu : B ∩ p.M.A p.v = p.M.A (p.t i) ∩ p.M.A p.v := by
    ext z
    have hn : z ∈ p.M.A p.v → z ≠ p.v := by rintro h rfl; exact p.M.loop _ h
    simp only [B,mem_inter,mem_erase]
    tauto
  have he : B \ p.M.A p.v = p.group {i} ∪ p.paired i := by
    ext z
    rw [mem_union,mem_sdiff,mem_erase,group_mem,paired,mem_biUnion]
    constructor
    · rintro ⟨⟨hn,hz⟩,hv⟩
      have hi := (p.has i z).mpr hz
      by_cases hm : p.mask z = {i}
      · exact .inl ⟨⟨hn,hv⟩,hm⟩
      have ht : 1 < (p.mask z).card := by
        by_contra! hs
        exact hm (Subset.antisymm (fun j hj => mem_singleton.mpr (card_le_one.mp hs j hj i hi))
          (singleton_subset_iff.mpr hi))
      have hz' : z ∈ p.group (p.mask z) := p.group_mem.mpr ⟨⟨hn,hv⟩,rfl⟩
      exact .inr ⟨_,mem_filter.mpr ⟨(p.double_iff _).mpr
        ⟨le_antisymm (p.mask_size hn) ht,_,hz'⟩,hi⟩,hz'⟩
    · rintro (⟨ho,eq⟩|⟨S,hS,hz⟩)
      · exact ⟨⟨ho.1,(p.has i z).mp (eq.symm ▸ mem_singleton_self _)⟩,ho.2⟩
      obtain ⟨ho,eq⟩ := p.group_mem.mp hz
      exact ⟨⟨ho.1,(p.has i z).mp (eq.symm ▸ (mem_filter.mp hS).2)⟩,ho.2⟩
  have hd : Disjoint (p.group {i}) (p.paired i) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨S,hs,hm⟩ := mem_biUnion.mp hz'
    have eq : S = {i} := (p.group_mem.mp hm).2.symm.trans (p.group_mem.mp hz).2
    have ht := ((p.double_iff S).mp (mem_filter.mp hs).1).1
    rw [eq,card_singleton] at ht
    contradiction
  have eq := card_sdiff_add_card_inter B (p.M.A p.v)
  rw [he,hu,p.occupied,card_union_of_disjoint hd,p.paired_card] at eq
  omega

omit [Fintype V] in
lemma split_far (hx : p.Outer x) (hy : p.Outer y) (he : y ∈ p.M.R x)
    (i : Row) (hi : i.val < r) : i ∈ p.mask x ∨ i ∈ p.mask y := by
  have hm := p.M.meet ((p.marked i).mpr hi) he
  rw [p.has,p.has]
  exact (hm.resolve_left hx.2).resolve_left hy.2

/-- An endpoint with empty mask forces its mate to use both marked rows.
That mate is unique. The red capacity there bounds the number of free ends. -/
noncomputable def loose := (p.group ∅).filter fun x => ∃ y ∈ p.M.R x, p.Outer y

lemma loose_limit : p.loose.card ≤ 2 := by
  have forced (z : V) (hz : z ∈ p.loose) :
      ∃ y, p.Outer y ∧ z ∈ p.M.R y ∧ ∀ i : Row, i.val < r → i ∈ p.mask y := by
    obtain ⟨hz,y,hy,ho⟩ := mem_filter.mp hz
    obtain ⟨hout,hz⟩ := p.group_mem.mp hz
    refine ⟨y,ho,p.M.flip hy,fun i hi => ?_⟩
    exact (p.split_far hout ho hy i hi).resolve_left (by simp [hz])
  rcases p.loose.eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [h]
  obtain ⟨a,ha,_,ma⟩ := forced z hz
  have lo := p.low
  have haveTwo (u : V) (hu : ∀ i : Row, i.val < r → i ∈ p.mask u) :
      0 ∈ p.mask u ∧ 1 ∈ p.mask u := ⟨hu 0 (by omega),hu 1 (by omega)⟩
  obtain ⟨h₀,h₁⟩ := haveTwo a ma
  have upper : r ≤ 2 := by
    by_contra! he
    have ht : ({0,1,2} : Kind) ⊆ p.mask a :=
      insert_subset h₀ (insert_subset h₁ (singleton_subset_iff.mpr (ma 2 (by omega))))
    exact (show ¬ ({0,1,2} : Kind).card ≤ 2 by decide) ((card_le_card ht).trans (p.mask_size ha.1))
  refine le_trans (card_le_card ?_) ((p.M.cap a).trans upper)
  intro t ht
  obtain ⟨b,hb,hm,mb⟩ := forced t ht
  obtain ⟨hb₀,hb₁⟩ := haveTwo b mb
  have eq := p.common_unique (show (0 : Row) ≠ 1 by decide) hb.1 ha.1 hb₀ hb₁ h₀ h₁
  exact eq ▸ hm

lemma room (hn : 32 ≤ Fintype.card V) : 2 ≤ (p.group ∅).card := by
  let B := univ.biUnion fun i => p.M.A (p.t i)
  have hb : B.card ≤ 16 := by
    refine (card_biUnion_le_card_mul _ _ 4 fun i _ => p.M.four (p.t i)).trans ?_
    simp [Row]
  have hs : univ ⊆ insert p.v (p.M.A p.v ∪ B ∪ p.group ∅) := by
    intro z _
    by_cases he : z = p.v
    · exact mem_insert.mpr (.inl he)
    apply mem_insert_of_mem
    by_cases hv : z ∈ p.M.A p.v
    · exact mem_union_left _ (mem_union_left _ hv)
    by_cases hm : (p.mask z).Nonempty
    · obtain ⟨i,hi⟩ := hm
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,(p.has _ _).mp hi⟩))
    exact mem_union_right _ (p.group_mem.mpr ⟨⟨he,hv⟩,not_nonempty_iff_eq_empty.mp hm⟩)
  have hu := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_univ] at hu
  have := p.M.four p.v
  have := card_union_le (p.M.A p.v) B
  have := card_union_le (p.M.A p.v ∪ B) (p.group ∅)
  omega

structure Packing (p : Root V r) where
  spare : Finset V
  size : spare.card = 2
  covers : p.loose ⊆ spare
  empty : spare ⊆ p.group ∅

lemma pack (hn : 32 ≤ Fintype.card V) : Nonempty (Packing p) := by
  obtain ⟨S,hs,he,hc⟩ := exists_subsuperset_card_eq
    (show p.loose ⊆ p.group ∅ from filter_subset _ _) p.loose_limit (p.room hn)
  exact ⟨S,hc,hs,he⟩

end ErdosNesetrilDelta4.Appendix.Tree.Root
