module

public import ErdosNesetrilDelta4.StarEndpoints

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure Obstruction (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset G.edgeSet) : Prop where
  degree : ∀ x, G.degree x ≤ 4
  hubs : NoHubs G
  clique : (conflictGraph G).IsClique (Q : Set G.edgeSet)
  clean : ∀ e ∈ Q, ¬Triangular e
  large : 10 ≤ Q.card
  heavy : 55/36 < score Q

variable {Q : Finset G.edgeSet}

lemma Obstruction.truncate (h : Obstruction G Q) :
    ∃ R : Finset G.edgeSet, Obstruction G R ∧ R.card ≤ 14 := by
  by_cases hs : Q.card ≤ 14
  · exact ⟨Q,h,hs⟩
  obtain ⟨R,hr,h14⟩ := exists_subset_card_eq (show 14 ≤ Q.card by omega)
  have clean (e : G.edgeSet) (he : e ∈ R) : ¬Triangular e := h.clean _ (hr he)
  exact ⟨R,⟨h.degree,h.hubs,fun _ he _ hf => h.clique (hr he) (hr hf),clean,by omega,
    large_score h.degree h.hubs clean h14.ge⟩,h14.le⟩

lemma Obstruction.pullback (h : Obstruction G Q) {W : Type*} [Fintype W] [DecidableEq W]
    (f : W ↪ V) (hs : ∀ e ∈ Q, ∀ x ∈ e.val, ∃ w, f w = x) :
    ∃ R : Finset (G.comap f).edgeSet, Obstruction (G.comap f) R ∧ R.card = Q.card := by
  let R := (univ : Finset (G.comap f).edgeSet).filter fun e => embedSite f G e ∈ Q
  have project (e : (G.comap f).edgeSet) (he : e ∈ R) : embedSite f G e ∈ Q :=
    (mem_filter.mp he).2
  have heq : R.image (embedSite f G) = Q := by
    ext e
    constructor
    · intro he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact project x hx
    · intro he
      obtain ⟨a,b,hab,rfl⟩ := site_cases e
      obtain ⟨x,rfl⟩ := hs _ he _ (Sym2.mem_mk_left _ _)
      obtain ⟨y,rfl⟩ := hs _ he _ (Sym2.mem_mk_right _ _)
      have hxy : (G.comap f).Adj x y := hab
      exact mem_image.mpr ⟨site hxy,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have hr : R.card = Q.card := by
    rw [← heq,card_image_of_injective _ (embed_inj f G)]
  have hle := score_mono f R
  rw [heq] at hle
  refine ⟨R,⟨restrict_degree f h.degree,restrict_hubs f h.hubs,?_,?_,
    h.large.trans hr.ge,h.heavy.trans_le hle⟩,hr⟩
  · intro x hx y hy hne
    exact reflect_conflict f (h.clique (project _ hx) (project _ hy) ((embed_inj f G).ne hne))
  · intro e he ht
    exact h.clean _ (project _ he) (embed_triangle f ht)

/-- It suffices to exclude labelled obstructions with 10 through 14 marked
sites and no more than 17 vertices. Vertices outside their endpoints can
only add squares. -/
theorem Obstruction.small (h : Obstruction G Q) :
    ∃ n ≤ 17, ∃ F : SimpleGraph (Fin n), ∃ inst : DecidableRel F.Adj,
      ∃ R : Finset F.edgeSet, @Obstruction (Fin n) _ _ F inst R ∧ R.card ≤ 14 ∧ n ≤ 2*R.card := by
  obtain ⟨T,ht,h14⟩ := h.truncate
  let S := endpoints T
  have hn : S.card ≤ 17 := endpoint_bound ht.degree ht.hubs ht.clique ht.large
  have hb : S.card ≤ T.card * 2 := by
    apply card_biUnion_le_card_mul
    intro e _
    obtain ⟨x,y,hxy,rfl⟩ := site_cases e
    change s(x,y).toFinset.card ≤ 2
    rw [Sym2.toFinset_mk_eq,card_pair hxy.ne]
  let g : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let f : Fin S.card ↪ V := ⟨fun i => (g.symm i).val,Subtype.val_injective.comp g.symm.injective⟩
  have hs (e : G.edgeSet) (he : e ∈ T) (x : V) (hx : x ∈ e.val) : ∃ i, f i = x := by
    have hmem : x ∈ S := mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hx⟩
    refine ⟨g ⟨x,hmem⟩,?_⟩
    exact congrArg Subtype.val (g.symm_apply_apply ⟨x,hmem⟩)
  obtain ⟨R,hr,hr'⟩ := ht.pullback f hs
  exact ⟨S.card,hn,G.comap f,inferInstance,R,hr,by omega,by omega⟩

end ErdosNesetrilDelta4.Appendix
