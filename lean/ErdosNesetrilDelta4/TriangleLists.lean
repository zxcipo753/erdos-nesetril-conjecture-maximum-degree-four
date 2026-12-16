module

public import ErdosNesetrilDelta4.Partial

@[expose] public section

namespace ErdosNesetrilDelta4

open Finset SimpleGraph

abbrev Palette := Fin 20

lemma pair_cover_impossible {P A B C : Finset Palette}
    (hp : 12 ≤ P.card) (ha : A.card ≤ 6) (hb : B.card ≤ 6) (hc : C.card ≤ 6)
    (hab : P ⊆ A ∪ B) (hac : P ⊆ A ∪ C) (hbc : P ⊆ B ∪ C) : False := by
  have h := card_le_card hbc
  have h' := card_union_add_card_inter B C
  have hsub : P \ A ⊆ B ∩ C := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr
      ⟨(mem_union.mp (hab hi)).resolve_left hn, (mem_union.mp (hac hi)).resolve_left hn⟩
  have h'' := card_le_card hsub
  have := card_le_card_sdiff_add_card (s := P) (t := A)
  omega

/-- Hall for three edges. Each list may lose the same six spoke colors and
two of the three sets of six exterior colors. -/
theorem triangle_lists {W : Type*} [DecidableEq W] {x y z : W}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (L : W → Finset Palette)
    {S A B C : Finset Palette} (hs : S.card ≤ 6)
    (ha : A.card ≤ 6) (hb : B.card ≤ 6) (hc : C.card ≤ 6)
    (h₁ : ∀ i, i ∉ L x → i ∈ S ∪ (A ∪ B))
    (h₂ : ∀ i, i ∉ L y → i ∈ S ∪ (A ∪ C))
    (h₃ : ∀ i, i ∉ L z → i ∈ S ∪ (B ∪ C)) :
    ∃ f : ({x,y,z} : Finset W) → Palette, Function.Injective f ∧
      ∀ e : ({x,y,z} : Finset W), f e ∈ L e := by
  let T : Finset W := {x,y,z}
  have hT : T.card = 3 := card_triple_eq_three_iff.mpr ⟨hxy,hxz,hyz⟩
  have htwo (X Y : Finset Palette) (e : W) (hX : X.card ≤ 6) (hY : Y.card ≤ 6)
      (he : ∀ i, i ∉ L e → i ∈ S ∪ (X ∪ Y)) : 2 ≤ (L e).card := by
    have hsub : univ \ L e ⊆ S ∪ (X ∪ Y) := fun i hi => he i (mem_sdiff.mp hi).2
    have H := card_le_card hsub
    rw [card_univ_sdiff, Fintype.card_fin] at H
    have := card_union_le S (X ∪ Y)
    have := card_union_le X Y
    omega
  let F : T → Finset Palette := fun e => L e
  apply (all_card_le_biUnion_card_iff_existsInjective' F).mp
  intro Q
  by_cases hQ : Q = univ
  · subst Q
    rw [card_univ, Fintype.card_coe, hT]
    by_contra! h
    let U := (univ : Finset T).biUnion F
    let P := (univ : Finset Palette) \ (S ∪ U)
    have hp : 12 ≤ P.card := by
      change U.card < 3 at h
      have := card_union_le S U
      unfold P
      rw [card_univ_sdiff, Fintype.card_fin]
      omega
    have pair (e : W) (he : e ∈ T) (D : Finset Palette)
        (hd : ∀ i, i ∉ L e → i ∈ S ∪ D) : P ⊆ D := by
      intro i hi
      obtain ⟨hn,hu⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hi).2)
      have hne : i ∉ L e :=
        fun hl => hu (mem_biUnion.mpr ⟨⟨e,he⟩, mem_univ _, hl⟩)
      exact (mem_union.mp (hd i hne)).resolve_left hn
    exact pair_cover_impossible hp ha hb hc (pair x (by simp [T]) _ h₁)
      (pair y (by simp [T]) _ h₂) (pair z (by simp [T]) _ h₃)
  · have hl := lt_of_le_of_ne (card_le_univ Q) (fun h => hQ (Q.eq_univ_of_card h))
    rw [Fintype.card_coe, hT] at hl
    rcases Q.eq_empty_or_nonempty with h | ⟨e,he⟩
    · simp [h]
    have hf : 2 ≤ (F e).card := by
      obtain ⟨a,ha'⟩ := e
      change 2 ≤ (L a).card
      simp only [T, mem_insert, mem_singleton] at ha'
      rcases ha' with rfl | rfl | rfl
      · exact htwo _ _ _ ha hb h₁
      · exact htwo _ _ _ ha hc h₂
      · exact htwo _ _ _ hb hc h₃
    exact (show Q.card ≤ 2 by omega).trans
      (hf.trans (card_le_card (subset_biUnion_of_mem F he)))

end ErdosNesetrilDelta4
