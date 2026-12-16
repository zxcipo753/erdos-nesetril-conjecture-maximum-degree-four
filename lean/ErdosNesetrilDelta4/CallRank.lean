module

public import ErdosNesetrilDelta4.ChooseStep

@[expose] public section

namespace ErdosNesetrilDelta4.Construct

open Finset SimpleGraph

universe u
variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset G.edgeSet} {N : ℕ}

lemma sites_le (h : ∀ z, G.degree z ≤ 4) (U : Finset G.edgeSet) :
    U.card ≤ 2 * Fintype.card V := by
  have hd := host_edge_bound h
  rw [edgeFinset_card] at hd
  exact (card_le_univ _).trans hd

def hostIndex (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :=
  rank (2*N) (Fintype.card V,2*Fintype.card V - G.edgeFinset.card)

def level (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset G.edgeSet) :=
  rank (2*N) (hostIndex N G,U.card)

theorem depth (h : ∀ v, G.degree v ≤ 4) (hN : Fintype.card V ≤ N) (U : Finset G.edgeSet) :
    level N G U < (2*N+1)^3 := by
  have hi : hostIndex N G < (2*N+1)^2 :=
    rank_bound (by change Fintype.card V ≤ 2*N; omega)
      (by change 2*Fintype.card V - G.edgeFinset.card ≤ 2*N; omega)
  have hl := Nat.mul_le_mul_right (2*N+1) (Nat.succ_le_of_lt hi)
  have := sites_le h U
  rw [level,rank,pow_succ]
  change hostIndex N G * (2*N+1) + U.card < (2*N+1)^2 * (2*N+1)
  rw [Nat.succ_mul] at hl
  omega

omit [LinearOrder V] in
theorem level_peel {R : Finset G.edgeSet} (h : R ⊂ U) (N : ℕ) :
    level N G R < level N G U :=
  Nat.add_lt_add_left (card_lt_card h) _

omit [LinearOrder V] in
theorem level_drop (hN : Fintype.card V ≤ N) {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (hd : ∀ w, F.degree w ≤ 4)
    (hsm : Fintype.card W < Fintype.card V ∨
      (Fintype.card W = Fintype.card V ∧ G.edgeFinset.card < F.edgeFinset.card))
    (U : Finset G.edgeSet) : level N F univ < level N G U := by
  have hn : Fintype.card W ≤ N := by omega
  have hsmall : hostIndex N F < hostIndex N G := by
    apply rank_decrease
    · change 2*Fintype.card W - F.edgeFinset.card ≤ 2*N
      omega
    · change Fintype.card W < Fintype.card V ∨
        (Fintype.card W = Fintype.card V ∧
          2*Fintype.card W - F.edgeFinset.card < 2*Fintype.card V - G.edgeFinset.card)
      have := host_edge_bound hd
      omega
  have hs := sites_le hd univ
  exact rank_decrease (p := (hostIndex N G,U.card)) (q := (hostIndex N F,(univ : Finset F.edgeSet).card))
    (K := 2*N) (show (univ : Finset F.edgeSet).card ≤ 2*N by omega) (Or.inl hsmall)

omit [LinearOrder V] in
lemma induced_four (h : ∀ v, G.degree v ≤ 4) (S : Finset V) :
    ∀ w, (G.induce (S : Set V)).degree w ≤ 4 := by
  intro w
  rw [contacts_degree_induce]
  exact (contacts_le_degree G _ _).trans (h _)

lemma more {a b : V} (hne : a ≠ b) (ha : ¬G.Adj a b) :
    G.edgeFinset.card < (addLink G a b hne).edgeFinset.card := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (edgeFinset_subset_edgeFinset.mpr (addLink_le hne))).mpr ?_
  have hf : (addLink G a b hne).Adj a b := .inr (.inl ⟨rfl,rfl⟩)
  exact ⟨s(a,b),SimpleGraph.mem_edgeFinset.mpr hf,fun h => ha (SimpleGraph.mem_edgeFinset.mp h)⟩

/-- In the terminal case the numerical profile discharges the criterion for
the insertion machine on the active sites in endpoint order. -/
def terminal (hr : ∀ v, G.degree v = 4) (a : Active G U) (hn : NoHubs G)
    (hp : NoPatch G) : Answer G U := by
  let W := (U : Set G.edgeSet)
  let H := (conflictGraph G).induce W
  letI : LinearOrder W := LinearOrder.lift' (fun e => edgeKey e.val.val)
    (edgeKey_inj.comp (Subtype.val_injective.comp Subtype.val_injective))
  have hd : ∀ z, H.degree z ≤ 24 := active_degree_bound (fun v => (hr v).le) U
  have hcl (Q : Finset W) (hq : H.IsClique (Q : Set W)) :
      (∑ z ∈ Q, reciprocal 10 (H.degree z)) ≤ 8/5 := by
    obtain ⟨hs,hf⟩ := active_profile hr a hn hp Q hq
    have hu := weight_67_42 (fun z => H.degree z) Q (fun z _ => hd z) hs hf
    exact hu.1.trans hu.2.le
  let ht : 1 ≤ (10 : ℕ) := by decide
  let c := Search.color H 24 ht
  have hc : ProperOn H univ c :=
    Search.color_ok hd ht (fun z => (hd z).trans_lt (by decide)) hcl
  refine ⟨fun e => if he : e ∈ U then c ⟨e,he⟩ else 0,?_⟩
  intro e he g hg ha
  dsimp only
  rw [dite_eq_left he,dite_eq_left hg]
  exact hc (mem_univ ⟨e,he⟩) (mem_univ ⟨g,hg⟩) (show H.Adj ⟨e,he⟩ ⟨g,hg⟩ from ha)

end ErdosNesetrilDelta4.Construct
