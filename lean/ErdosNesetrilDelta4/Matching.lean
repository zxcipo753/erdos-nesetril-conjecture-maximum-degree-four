module

public import ErdosNesetrilDelta4.TriangleLists

@[expose] public section

namespace ErdosNesetrilDelta4

open Finset SimpleGraph
open scoped Classical

variable {W : Type*} [DecidableEq W]

lemma hall_on (T : Finset W) (L : W → Finset Palette)
    (h : ∀ S ⊆ T, S.card ≤ (S.biUnion L).card) :
    ∃ c : W → Palette, Set.InjOn c T ∧ ∀ x ∈ T, c x ∈ L x := by
  have hh (S : Finset T) : S.card ≤ (S.biUnion fun x => L x.val).card := by
    have hs : S.image Subtype.val ⊆ T := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact z.property
    have h' := h _ hs
    have hb : (S.image Subtype.val).biUnion L = S.biUnion fun x => L x.val := by
      ext a; simp
    rwa [card_image_of_injective _ Subtype.val_injective, hb] at h'
  obtain ⟨f,hf,hL⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun x : T => L x.val)).mp hh
  let c := fun x => if hx : x ∈ T then f ⟨x,hx⟩ else 0
  have hc (x : W) (hx : x ∈ T) : c x = f ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨c,?_,fun x hx => by rw [hc x hx]; exact hL ⟨x,hx⟩⟩
  intro a ha b hb he
  rw [hc _ ha,hc _ hb] at he
  exact congrArg Subtype.val (hf he)

def ends (p : W × W) : Finset W := {p.1,p.2}

/-- A collection of disjoint pairs of nonadjacent vertices. -/
structure MissingPairs (D : SimpleGraph W) (T M₀ : Finset W) (M : Finset (W × W)) : Prop where
  apart : (M : Set (W × W)).PairwiseDisjoint ends
  distinct : ∀ p ∈ M, p.1 ≠ p.2
  nonedge : ∀ p ∈ M, ¬D.Adj p.1 p.2
  sub : ∀ p ∈ M, ends p ⊆ T
  avoid : ∀ p ∈ M, Disjoint (ends p) M₀
  big : M₀ ⊆ T
  three : M₀.card = 3
  size : T.card = 2*M.card + 4

variable {D : SimpleGraph W} {T H S : Finset W} {M : Finset (W × W)}

lemma MissingPairs.omissions (h : MissingPairs D T H M)
    (hs : ∀ p ∈ M, ¬ ends p ⊆ S) :
    M.card ≤ ((T \ S) \ H).card := by
  let f (p : W × W) := if p.1 ∈ S then p.2 else p.1
  have hf (p : W × W) (hp : p ∈ M) : f p ∈ ends p ∧ f p ∉ S := by
    have hm := hs p hp
    simp only [ends,insert_subset_iff,singleton_subset_iff] at hm
    unfold f
    split <;> simp only [ends,mem_insert,mem_singleton] <;> grind
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hm,hn⟩ := hf p hp
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h.sub p hp hm,hn⟩,
      disjoint_left.mp (h.avoid p hp) hm⟩
  · intro p hp q hq he
    by_contra hn
    exact disjoint_left.mp (h.apart hp hq hn) (hf p hp).1 (he.symm ▸ (hf q hq).1)

lemma MissingPairs.reduce (h : MissingPairs D T H M) {p : W × W} (hp : p ∈ M) :
    MissingPairs D (T \ ends p) H (M.erase p) := by
  have hh (q : W × W) (hq : q ∈ M.erase p) : q ∈ M := (mem_erase.mp hq).2
  refine ⟨?_,fun q hq => h.distinct _ (hh q hq),fun q hq => h.nonedge _ (hh q hq),
    ?_,fun q hq => h.avoid _ (hh q hq),?_,h.three,?_⟩
  · intro q hq r hr
    exact h.apart (hh q hq) (hh r hr)
  · intro q hq z hz
    exact mem_sdiff.mpr ⟨h.sub q (hh _ hq) hz,
      disjoint_left.mp (h.apart (hh _ hq) hp (mem_erase.mp hq).1) hz⟩
  · intro z hz
    exact mem_sdiff.mpr ⟨h.big hz,disjoint_left.mp (h.avoid _ hp).symm hz⟩
  · have h₂ : (ends p).card = 2 := card_pair (h.distinct _ hp)
    rw [card_sdiff_of_subset (h.sub _ hp),h₂,h.size]
    have := card_erase_add_one hp
    omega

lemma MissingPairs.hall (h : MissingPairs D T H M) (L : W → Finset Palette)
    (low : ∀ x ∈ T, M.card + 2 ≤ (L x).card)
    (high : ∀ x ∈ H, M.card + 4 ≤ (L x).card)
    (dis : ∀ p ∈ M, Disjoint (L p.1) (L p.2)) :
    ∀ S ⊆ T, S.card ≤ (S.biUnion L).card := by
  intro S hs
  have hsize := h.size
  by_cases both : ∃ p ∈ M, ends p ⊆ S
  · obtain ⟨p,hp,hp'⟩ := both
    have h₁ := hp' (show p.1 ∈ ends p from mem_insert_self _ _)
    have h₂ := hp' (show p.2 ∈ ends p from mem_insert_of_mem (mem_singleton_self _))
    have hle := card_le_card (union_subset (subset_biUnion_of_mem L h₁) (subset_biUnion_of_mem L h₂))
    rw [card_union_of_disjoint (dis p hp)] at hle
    have := low p.1 (hs h₁)
    have := low p.2 (hs h₂)
    have := card_le_card hs
    omega
  have ho := h.omissions (S := S) (fun p hp hsub => both ⟨p,hp,hsub⟩)
  have ht := card_sdiff_add_card_eq_card hs
  by_cases hit : ∃ x ∈ S, x ∈ H
  · obtain ⟨x,hx,hx'⟩ := hit
    have hle := (high x hx').trans (card_le_card (subset_biUnion_of_mem L hx))
    have h' := card_le_card (show (T \ S) \ H ⊆ T \ S from sdiff_subset)
    omega
  push Not at hit
  have hsub : H ⊆ T \ S :=
    fun x hx => mem_sdiff.mpr ⟨h.big hx,fun h' => hit x h' hx⟩
  have := card_sdiff_add_card_eq_card hsub
  have := h.three
  rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  have := (low x (hs hx)).trans (card_le_card (subset_biUnion_of_mem L hx))
  omega

/-- List coloring of the patch, including all intermediate matching sizes. -/
theorem MissingPairs.color (h : MissingPairs D T H M) (L : W → Finset Palette)
    (low : ∀ x ∈ T, M.card + 2 ≤ (L x).card)
    (high : ∀ x ∈ H, M.card + 4 ≤ (L x).card) :
    ∃ c : W → Palette, ProperOn D T c ∧ ∀ x ∈ T, c x ∈ L x := by
  induction M using Finset.strongInductionOn generalizing T L with
  | _ M ih =>
    by_cases hd : ∀ p ∈ M, Disjoint (L p.1) (L p.2)
    · obtain ⟨c,hc,hL⟩ := hall_on T L (h.hall L low high hd)
      exact ⟨c,fun _ hx _ hy ha he => ha.ne (hc hx hy he),hL⟩
    have hbad : ∃ p ∈ M, ¬ Disjoint (L p.1) (L p.2) := by
      by_contra! good
      exact hd good
    obtain ⟨p,hp,hn⟩ := hbad
    obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hn
    let L' := fun z => (L z).erase a
    have hm := card_erase_add_one hp
    have hlow (z : W) (hz : z ∈ T \ ends p) : (M.erase p).card + 2 ≤ (L' z).card := by
      have := low z (mem_sdiff.mp hz).1
      have := pred_card_le_card_erase (a := a) (s := L z)
      unfold L'
      omega
    have hhigh (z : W) (hz : z ∈ H) : (M.erase p).card + 4 ≤ (L' z).card := by
      have := high z hz
      have := pred_card_le_card_erase (a := a) (s := L z)
      unfold L'
      omega
    obtain ⟨c,hc,hc'⟩ := ih _ (erase_ssubset hp) (h.reduce hp) L' hlow hhigh
    let d := fun z => if z ∈ ends p then a else c z
    refine ⟨d,?_,?_⟩
    · intro u hu v hv hadj
      unfold d
      split <;> split
      · rename_i hu' hv'
        simp only [ends,mem_insert,mem_singleton] at hu' hv'
        have hne := hadj.ne
        have hrev := hadj.symm
        have hno := h.nonedge p hp
        grind
      · rename_i _ hv'
        exact (mem_erase.mp (hc' v (mem_sdiff.mpr ⟨hv,hv'⟩))).1.symm
      · rename_i hu' _
        exact (mem_erase.mp (hc' u (mem_sdiff.mpr ⟨hu,hu'⟩))).1
      · rename_i hu' hv'
        exact hc (mem_sdiff.mpr ⟨hu,hu'⟩) (mem_sdiff.mpr ⟨hv,hv'⟩) hadj
    · intro z hz
      unfold d
      split
      · rename_i he
        simp only [ends,mem_insert,mem_singleton] at he
        rcases he with rfl | rfl
        · exact ha
        · exact hb
      · rename_i he
        exact (mem_erase.mp (hc' z (mem_sdiff.mpr ⟨hz,he⟩))).2

end ErdosNesetrilDelta4
