module

public import ErdosNesetrilDelta4.LinearEndpoints

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q : Finset G.edgeSet}

def second (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :=
  (G.neighborFinset v).biUnion fun i => (G.neighborFinset i).erase v

def ball (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :=
  insert v (G.neighborFinset v ∪ second G v)

lemma ball_size (hd : ∀ v, G.degree v ≤ 4) (v : V) : (ball G v).card ≤ 17 := by
  have hi (i : V) (hm : i ∈ G.neighborFinset v) : ((G.neighborFinset i).erase v).card ≤ 3 := by
    have := rim_side ((G.mem_neighborFinset _ _).mp hm).symm
    have := hd i
    omega
  have hs : (second G v).card ≤ (G.neighborFinset v).card * 3 :=
    card_biUnion_le_card_mul _ _ _ hi
  have hn : (G.neighborFinset v).card ≤ 4 := (G.card_neighborFinset_eq_degree v).le.trans (hd v)
  have hu := card_union_le (G.neighborFinset v) (second G v)
  exact (card_insert_le _ _).trans (by omega)

lemma two_step {v w x : V} (h : G.Adj v w) (k : G.Adj w x) : x ∈ ball G v := by
  by_cases he : x = v
  · exact mem_insert.mpr (Or.inl he)
  · exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨w,(G.mem_neighborFinset _ _).mpr h,mem_erase.mpr ⟨he,(G.mem_neighborFinset _ _).mpr k⟩⟩))

lemma red_neighbors (Q : Finset G.edgeSet) (v : V) :
    (incident Q v).card = ((G.neighborFinset v).filter (Mark Q v)).card := by
  apply Hub.incident_from (filter_subset _ _)
  intro i hi
  rw [mem_filter]
  exact ⟨fun he => ⟨(G.mem_neighborFinset _ _).mpr hi,hi,he⟩,fun h => h.2.mem⟩

lemma star_endpoints (hn : NoHubs G) (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet))
    {v : V} (hv : 3 ≤ (incident Q v).card) : endpoints Q ⊆ ball G v := by
  intro x hx
  obtain ⟨e,he,hm⟩ := endpoint.mp hx
  obtain ⟨y,hxy,rfl⟩ := Hub.edge_at hm
  by_contra hfar
  have hxv : x ≠ v := fun h => hfar (mem_insert.mpr (Or.inl h))
  have hnot : ¬G.Adj v x := fun h =>
    hfar (mem_insert_of_mem (mem_union_left _ ((G.mem_neighborFinset _ _).mpr h)))
  have hyv : y ≠ v := by
    rintro rfl
    exact hnot hxy.symm
  have hy : ¬G.Adj v y := fun h => hfar (two_step h hxy.symm)
  have sub : (G.neighborFinset v).filter (Mark Q v) ⊆ G.neighborFinset v ∩ G.neighborFinset y := by
    intro i hi
    obtain ⟨hi,hred⟩ := mem_filter.mp hi
    have hix : i ≠ x := by
      rintro rfl
      exact hnot hred.adj
    have hiy : i ≠ y := by
      rintro rfl
      exact hy hred.adj
    have hnem : ¬G.Adj i x := fun h => hfar (two_step hred.adj h)
    have ha := Mark.reach hq hred (show Mark Q x y from ⟨hxy,he⟩)
    exact mem_inter.mpr ⟨hi,(G.mem_neighborFinset _ _).mpr (show G.Adj i y by grind).symm⟩
  rw [red_neighbors] at hv
  have := (card_le_card sub).trans (hn _ _ hyv.symm)
  omega

/-- A uniform bound under just the appendix hypotheses. A red degree of
three puts all marked endpoints in one radius-two ball. At lower red degree
the summed rim inequalities give the stronger bound of fifteen. -/
theorem endpoint_bound (hd : ∀ v, G.degree v ≤ 4) (hn : NoHubs G)
    (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet)) (ht : 10 ≤ Q.card) :
    (endpoints Q).card ≤ 17 := by
  by_cases h : ∀ x, (incident Q x).card ≤ 2
  · exact (linear_endpoints hd h hq ht).trans (by decide)
  push Not at h
  obtain ⟨v,hv⟩ := h
  exact (card_le_card (star_endpoints hn hq hv)).trans (ball_size hd v)

end ErdosNesetrilDelta4.Appendix
