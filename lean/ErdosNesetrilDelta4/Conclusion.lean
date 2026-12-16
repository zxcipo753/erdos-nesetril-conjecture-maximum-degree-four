module

public import ErdosNesetrilDelta4.CommonExit
public import ErdosNesetrilDelta4.HubRestore
public import ErdosNesetrilDelta4.Patch
public import ErdosNesetrilDelta4.Bounds

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset G.edgeSet}

theorem active_clique_size (hr : ∀ z, G.degree z = 4) (a : Active G U)
    (hn : NoHubs G) (hp : NoPatch G) {Q : Finset G.edgeSet} (hs : Q ⊆ U)
    (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet)) : Q.card ≤ 10 := by
  by_contra! hh
  obtain ⟨p,rfl,rfl⟩ := red_maximum hr a hn hp hs hq (by omega)
  exact hh.not_ge p.clique_bound

lemma active_degree_bound (h : ∀ z, G.degree z ≤ 4) (U : Finset G.edgeSet)
    (e : (U : Set G.edgeSet)) :
    ((conflictGraph G).induce (U : Set G.edgeSet)).degree e ≤ 24 := by
  rw [contacts_degree_induce]
  exact conflict_bound h U _

theorem active_profile (hr : ∀ z, G.degree z = 4) (a : Active G U)
    (hn : NoHubs G) (hp : NoPatch G) (Q : Finset (U : Set G.edgeSet))
    (hq : ((conflictGraph G).induce (U : Set G.edgeSet)).IsClique (Q : Set (U : Set G.edgeSet))) :
    let H := (conflictGraph G).induce (U : Set G.edgeSet)
    Q.card ≤ 10 ∧ (Q.filter fun e => H.degree e = 24).card ≤ 7 := by
  obtain ⟨hs,hc⟩ := ambient_clique Q hq
  obtain ⟨hs',hc',hf⟩ := induced_full_filter Q hq
  have hsize := active_clique_size hr a hn hp hs hc
  have hfull := full_sites_bound hr a hn hp hs' hc' hf
  rw [card_image_of_injective _ Subtype.val_injective] at hsize hfull
  exact ⟨hsize,hfull⟩

theorem active_weight (hr : ∀ z, G.degree z = 4) (a : Active G U)
    (hn : NoHubs G) (hp : NoPatch G) (Q : Finset (U : Set G.edgeSet))
    (hq : ((conflictGraph G).induce (U : Set G.edgeSet)).IsClique (Q : Set (U : Set G.edgeSet))) :
    let H := (conflictGraph G).induce (U : Set G.edgeSet)
    Q.card ≤ 10 ∧ (Q.filter fun e => H.degree e = 24).card ≤ 7 ∧
      (∑ z ∈ Q, (1 : ℚ)/(30 - H.degree z)) ≤ 67/42 ∧ (67 : ℚ)/42 < 8/5 := by
  let H := (conflictGraph G).induce (U : Set G.edgeSet)
  obtain ⟨hs,hf⟩ := active_profile hr a hn hp Q hq
  have h := weight_67_42 (fun e => H.degree e) Q
    (fun e _ => active_degree_bound (fun z => (hr z).le) U e) hs hf
  refine ⟨hs,hf,?_,h.2⟩
  have hm : (3 : ℚ) * (10 : ℕ) = 30 := by norm_num
  simpa only [reciprocal,hm] using h.1

theorem MinimalHost.impossible (m : MinimalHost G) : False := by
  obtain ⟨S,hS⟩ := m.critical
  have hr := m.regular hS.toActive
  have hn := Hub.exclusion m
  have hp := patch_exclusion hS hr hn
  obtain ⟨c⟩ := color_by_profile (active_degree_bound m.four S)
    (active_profile hr hS.toActive hn hp)
  obtain ⟨d,hd,_⟩ := array_of_induced (k := 19) c
  exact hS.bad ⟨d,hd⟩

/-- A single rank, with radix fixed by the initial order, implements the two
nested minimizations. It applies to induced hosts on different vertex types. -/
theorem strong_induction (N r : ℕ) :
    ∀ {W : Type u} [Fintype W] [DecidableEq W] (D : SimpleGraph W) [DecidableRel D.Adj],
      (∀ z, D.degree z ≤ 4) → Fintype.card W ≤ N →
      rank (2*N) (Fintype.card W,2*Fintype.card W-D.edgeFinset.card) = r → Strong20 D := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro W _ _ D _ hd hN heq
    by_contra hbad
    apply MinimalHost.impossible (G := D)
    refine ⟨hd,hbad,?_⟩
    intro X _ _ F _ hf hsm
    have hN' : Fintype.card X ≤ N := by omega
    apply ih (rank (2*N) (Fintype.card X,2*Fintype.card X-F.edgeFinset.card)) _ F hf hN' rfl
    rw [← heq]
    apply rank_decrease
    · change 2*Fintype.card X - F.edgeFinset.card ≤ 2*N
      omega
    · change Fintype.card X < Fintype.card W ∨
        (Fintype.card X = Fintype.card W ∧
          2*Fintype.card X-F.edgeFinset.card < 2*Fintype.card W-D.edgeFinset.card)
      have := host_edge_bound hf
      omega

theorem strong_proof (h : ∀ v, G.degree v ≤ 4) : Strong20 G :=
  strong_induction (Fintype.card V) _ G h le_rfl rfl

end ErdosNesetrilDelta4
