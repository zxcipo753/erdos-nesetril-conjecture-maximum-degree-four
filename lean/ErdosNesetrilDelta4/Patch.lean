module

public import ErdosNesetrilDelta4.PatchSites

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : Fin 8 → V}

namespace Patch

def Frame.large (h : Frame G p) : Finset G.edgeSet := {h.e 0,h.e 1,h.e 2}

def Frame.matching (h : Frame G p) : Finset (G.edgeSet × G.edgeSet) :=
  {(h.e 4,h.e 5),(h.e 6,h.e 7),(h.e 8,h.e 9)}

lemma Frame.matching_size (h : Frame G p) : h.matching.card = 3 := by
  rw [Frame.matching,card_triple_eq_three_iff]
  simp [h.injective.eq_iff]

lemma Frame.pairs (h : Frame G p) :
    MissingPairs (conflictGraph G) h.sites h.large h.matching := by
  constructor
  · intro a ha b hb hn
    change a ∈ h.matching at ha
    change b ∈ h.matching at hb
    simp only [Frame.matching,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | simp [ends,Finset.disjoint_left,h.injective.eq_iff]
  · intro a ha
    simp only [Frame.matching,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [h.injective.eq_iff]
  · intro a ha
    simp only [Frame.matching,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> rw [h.conflict] <;> decide
  · intro a ha
    simp only [Frame.matching,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;>
      exact insert_subset (h.mem _) (singleton_subset_iff.mpr (h.mem _))
  · intro a ha
    simp only [Frame.matching,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;>
      simp [Frame.large,ends,Finset.disjoint_left,h.injective.eq_iff]
  · exact insert_subset (h.mem _) (insert_subset (h.mem _) (singleton_subset_iff.mpr (h.mem _)))
  · rw [Frame.large,card_triple_eq_three_iff]
    simp [h.injective.eq_iff]
  · rw [h.card,h.matching_size]

theorem Frame.extend [Fintype V] [DecidableRel G.Adj] (h : Frame G p)
    (hg : ∀ v, G.degree v ≤ 4) {S : Finset G.edgeSet} (hd : Disjoint h.sites S)
    {c : G.edgeSet → Palette} (hc : ProperOn (conflictGraph G) S c) :
    ∃ d, ProperOn (conflictGraph G) (S ∪ h.sites) d ∧ ∀ z ∈ S, d z = c z := by
  let L := available (conflictGraph G) S c
  have low (z : G.edgeSet) (hz : z ∈ h.sites) : h.matching.card + 2 ≤ (L z).card := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rw [h.matching_size]
    have h' := h.list_size hg hd c i
    unfold L
    split at h' <;> omega
  have high (z : G.edgeSet) (hz : z ∈ h.large) : h.matching.card + 4 ≤ (L z).card := by
    rw [h.matching_size]
    simp only [Frame.large,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact h.list_size hg hd c 0
    · exact h.list_size hg hd c 1
    · exact h.list_size hg hd c 2
  obtain ⟨f,hf,hl⟩ := h.pairs.color L low high
  exact hc.extend_block hd (fun z => f z.val) (fun z => hl _ z.property)
    (fun a b => hf a.property b.property)

end Patch

/-- In a critical active set, a square-graph triangle would allow the
ten-site assignment to be restored and then restricted back to the active sites. -/
theorem patch_exclusion [Fintype V] [DecidableRel G.Adj] {U : Finset G.edgeSet}
    (a : Critical G U) (hr : ∀ v, G.degree v = 4) (hn : NoHubs G) : NoPatch G := by
  intro v i j k hij hik hjk
  obtain ⟨q,hq,hv,star⟩ := Patch.frame_of_links a.toActive hr hn hij hik hjk
  obtain ⟨w,hw,he⟩ := a.toActive.at_vertex v
  obtain ⟨r,hr'⟩ := star w hw
  have hx : site hw ∈ hq.sites := by
    have eq : hq.e ⟨r.val,by omega⟩ = site hw := by
      apply site_eq_iff.mpr
      left
      fin_cases r <;> exact ⟨hv,hr'⟩
    exact eq ▸ hq.mem _
  have hlt : U \ hq.sites ⊂ U :=
    (ssubset_iff_of_subset sdiff_subset).mpr ⟨_,he,fun h => (mem_sdiff.mp h).2 hx⟩
  obtain ⟨c,hc⟩ := a.smaller _ hlt
  obtain ⟨d,hd,_⟩ := hq.extend (fun z => (hr z).le) disjoint_sdiff hc
  apply a.bad
  refine ⟨d,hd.mono ?_⟩
  intro z hz
  by_cases h : z ∈ hq.sites
  · exact mem_union_right _ h
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)

end ErdosNesetrilDelta4
