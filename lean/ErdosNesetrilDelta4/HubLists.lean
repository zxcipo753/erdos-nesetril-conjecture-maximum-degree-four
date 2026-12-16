module

public import ErdosNesetrilDelta4.Repeat

@[expose] public section

namespace ErdosNesetrilDelta4.Hub

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

def coreColors (I : Finset V) (D : V → Finset Palette) : Finset Palette :=
  univ.filter fun c => ∀ i ∈ I, c ∈ D i

omit [DecidableEq V] in
lemma core_subset {I : Finset V} {D : V → Finset Palette} {i : V} (hi : i ∈ I) :
    coreColors I D ⊆ D i := fun _ hc => (mem_filter.mp hc).2 _ hi

def centerList (A : Finset Palette) (D Z : V → Finset Palette) (p : V × V) :
    Finset Palette := univ \ (A ∪ D p.1 ∪ Z p.2)

lemma hall_cover {W : Type*} (S : Finset W) (L : W → Finset Palette) (P : Finset Palette)
    (hn : S.card + P.card ≤ 20)
    (h : ∀ c, (∀ x ∈ S, c ∉ L x) → c ∈ P) : S.card ≤ (S.biUnion L).card := by
  have hs : univ \ S.biUnion L ⊆ P := by
    intro c hc
    exact h c (fun x hx hcx => (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨x,hx,hcx⟩))
  have := card_le_card hs
  rw [card_univ_sdiff,Fintype.card_fin] at this
  omega

/-- Three rows have two exterior stars meeting in at most one color.
Four rows have no exterior stars. A is the combined spoke and end palette. -/
theorem center_hall (I : Finset V) {a b : V} (hab : a ≠ b)
    (A : Finset Palette) (D Z : V → Finset Palette)
    (hk : I.card = 3 ∨ I.card = 4) (ha : A.card ≤ 8)
    (hd : ∀ i ∈ I, (D i).card ≤ 6)
    (hz : ∀ s ∈ ({a,b} : Finset V), (Z s).card ≤ 3*(4-I.card))
    (hzz : (Z a ∩ Z b).card ≤ 4-I.card)
    (hbudget : A.card + (coreColors I D).card ≤ 16-I.card) :
    ∃ f : V × V → Palette, Set.InjOn f (I ×ˢ {a,b} : Finset (V × V)) ∧
      ∀ p ∈ I ×ˢ ({a,b} : Finset V), f p ∈ centerList A D Z p := by
  apply hall_on
  intro S hs
  have hmax := card_le_card hs
  rw [card_product,card_pair hab] at hmax
  have rows (p : V × V) (hp : p ∈ S) := (mem_product.mp (hs hp)).1
  have side (p : V × V) (hp : p ∈ S) := (mem_product.mp (hs hp)).2
  have avoid (c : Palette) (hc : ∀ p ∈ S, c ∉ centerList A D Z p)
      (p : V × V) (hp : p ∈ S) : c ∈ A ∪ D p.1 ∪ Z p.2 := by
    by_contra hn
    exact hc p hp (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · simp [he]
  by_cases small : S.card ≤ 6 - 3*(4-I.card)
  · apply hall_cover S _ (A ∪ D p.1 ∪ Z p.2)
    · have := card_union_le (A ∪ D p.1) (Z p.2)
      have := card_union_le A (D p.1)
      have := hd _ (rows p hp)
      have := hz _ (side p hp)
      omega
    · exact fun c hc => avoid c hc _ hp
  have both (c : Palette) (hc : ∀ p ∈ S, c ∉ centerList A D Z p)
      (i : V) (h₁ : (i,a) ∈ S) (h₂ : (i,b) ∈ S) :
      c ∈ A ∪ D i ∪ (Z a ∩ Z b) := by
    have u : c ∈ A ∪ D i ∪ Z a := avoid c hc _ h₁
    have v : c ∈ A ∪ D i ∪ Z b := avoid c hc _ h₂
    simp only [mem_union,mem_inter] at u v ⊢
    tauto
  by_cases mid : S.card ≤ 5
  · have hlt : I.card < S.card := by omega
    obtain ⟨⟨i,u⟩,hu,⟨j,v⟩,hv,hne,heq⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := Prod.fst) (fun p hp => rows p hp)
    change i = j at heq
    subst j
    have hu' : u = a ∨ u = b := by simpa only [mem_insert,mem_singleton] using side _ hu
    have hv' : v = a ∨ v = b := by simpa only [mem_insert,mem_singleton] using side _ hv
    have hfull : (i,a) ∈ S ∧ (i,b) ∈ S := by grind
    apply hall_cover S _ (A ∪ D i ∪ (Z a ∩ Z b))
    · have hi : (D i).card ≤ 6 := hd _ (rows _ hu)
      have := card_union_le A (D i)
      have := card_union_le (A ∪ D i) (Z a ∩ Z b)
      omega
    · exact fun c hc => both c hc i hfull.1 hfull.2
  apply hall_cover S _ (A ∪ coreColors I D ∪ (Z a ∩ Z b))
  · have := card_union_le A (coreColors I D)
    have := card_union_le (A ∪ coreColors I D) (Z a ∩ Z b)
    omega
  intro c hc
  by_cases hca : c ∈ A
  · exact mem_union_left _ (mem_union_left _ hca)
  by_cases hcz : c ∈ Z a ∩ Z b
  · exact mem_union_right _ hcz
  apply mem_union_left
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i hi
  rcases hk with h3 | h4
  · have heq : S = I ×ˢ ({a,b} : Finset V) := by
      apply eq_of_subset_of_card_le hs
      rw [card_product,card_pair hab]
      omega
    have hu := both c hc i (by simp [heq,hi]) (by simp [heq,hi])
    exact (mem_union.mp ((mem_union.mp hu).resolve_right hcz)).resolve_left hca
  · have hit : ∃ p ∈ S, p.1 = i := by
      by_contra! hn
      have hsub : S ⊆ (I.erase i) ×ˢ ({a,b} : Finset V) :=
        fun q hq => mem_product.mpr ⟨mem_erase.mpr ⟨hn q hq,rows q hq⟩,side q hq⟩
      have hle := card_le_card hsub
      rw [card_product,card_erase_of_mem hi,card_pair hab,h4] at hle
      omega
    obtain ⟨q,hq,rfl⟩ := hit
    have hv : c ∉ Z q.2 := by
      intro hv
      have := card_pos.mpr (show (Z q.2).Nonempty from ⟨c,hv⟩)
      have := hz _ (side q hq)
      omega
    exact (mem_union.mp ((mem_union.mp (avoid c hc _ hq)).resolve_right hv)).resolve_left hca

end ErdosNesetrilDelta4.Hub
