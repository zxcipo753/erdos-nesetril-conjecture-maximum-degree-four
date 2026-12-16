module

public import ErdosNesetrilDelta4.Main

@[expose] public section

namespace ErdosNesetrilDelta4.Audit

open SimpleGraph Finset
open scoped Classical

theorem spec_gate_erdos_nesetril_delta_four.{u} :
    ErdosNesetrilDelta4.SpecGate.erdos_nesetril_delta_four.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
       (∀ v, G.degree v ≤ 4) → Nonempty ((conflictGraph G).Coloring (Fin 20))) := rfl

theorem spec_gate_pentagon_blowup_sharpness :
    ErdosNesetrilDelta4.SpecGate.pentagon_blowup_sharpness =
    (Fintype.card (Fin 5 × Fin 2) = 10 ∧
     (∀ v, pentagonBlowup.degree v = 4) ∧
     Fintype.card pentagonBlowup.edgeSet = 20 ∧
     Pairwise (conflictGraph pentagonBlowup).Adj ∧
     (∀ k : ℕ, k < 20 → IsEmpty ((conflictGraph pentagonBlowup).Coloring (Fin k))) ∧
     Nonempty ((conflictGraph pentagonBlowup).Coloring (Fin 20))) := rfl

theorem spec_gate_general_2t_coloring_criterion.{u} :
    ErdosNesetrilDelta4.SpecGate.general_2t_coloring_criterion.{u} =
    (∀ {W : Type u} [Fintype W] [DecidableEq W] (t : ℕ), 1 ≤ t →
       ∀ D : SimpleGraph W, (∀ z, D.degree z < 3*t) →
         (∀ Q : Finset W, D.IsClique (Q : Set W) →
           (∑ z ∈ Q, (1 : ℚ) / (3 * (t : ℚ) - D.degree z)) ≤ 8/5) →
         Nonempty (D.Coloring (Fin (2*t)))) := rfl

theorem spec_gate_tight_group_isolated_odd_cycle.{u} :
    ErdosNesetrilDelta4.SpecGate.tight_group_isolated_odd_cycle.{u} =
    (∀ {W : Type u} [Fintype W] [DecidableEq W] (D : SimpleGraph W)
       (t : ℕ) (U : Finset W) (x : W) (B : Fin t → Finset W) (i : Fin t),
       1 ≤ t → (¬ ∃ c : W → Fin (2*t), ProperOn D U c) → Optimal D U x B →
       (contacts D (B i) x).card = 2 →
       ∃ P : Finset W, Tight D x (B i) P ∧
         Piece D (insert x (B i)) (insert x P) ∧ OddCircuit D (insert x P) ∧
         ∀ y ∈ insert x P, Optimal D U y (rotated B i x y) ∧
           potential D (rotated B i x y) = potential D B ∧
           Tight D y (rotated B i x y i) ((insert x P).erase y)) := rfl

theorem spec_gate_triangular_sites_extension.{u} :
    ErdosNesetrilDelta4.SpecGate.triangular_sites_extension.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
       (∀ v, G.degree v ≤ 4) →
       ∀ c : ((conflictGraph G).induce {e | ¬ Triangular e}).Coloring (Fin 20),
         ∃ d : (conflictGraph G).Coloring (Fin 20),
           ∀ e : {e : G.edgeSet | ¬ Triangular e}, d e.val = c e) := rfl

theorem spec_gate_no_three_common_neighbors.{u} :
    ErdosNesetrilDelta4.SpecGate.no_three_common_neighbors.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V), MinimalHost G →
       ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2) := rfl

theorem spec_gate_three_squares_patch.{u} :
    ErdosNesetrilDelta4.SpecGate.three_squares_patch.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V), MinimalHost G →
       ∀ v : V, ∀ a b c : G.neighborSet v, (squareGraph G v).Adj a b →
         (squareGraph G v).Adj a c → ¬ (squareGraph G v).Adj b c) := rfl

theorem spec_gate_three_square_list_coloring.{u} :
    ErdosNesetrilDelta4.SpecGate.three_square_list_coloring.{u} =
    (∀ {W : Type u} [DecidableEq W] (D : SimpleGraph W) (T H : Finset W)
       (M : Finset (W × W)) (L : W → Finset (Fin 20)), MissingPairs D T H M →
       M.card = 3 → (∀ z ∈ T, 5 ≤ (L z).card) → (∀ z ∈ H, 7 ≤ (L z).card) →
       ∃ c : W → Fin 20, ProperOn D T c ∧ ∀ z ∈ T, c z ∈ L z) := rfl

theorem spec_gate_clique_card_and_weight_bound.{u} :
    ErdosNesetrilDelta4.SpecGate.clique_card_and_weight_bound.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset G.edgeSet),
       (∀ v, G.degree v = 4) → Active G U → NoHubs G → NoPatch G →
       let H := (conflictGraph G).induce (U : Set G.edgeSet)
       ∀ Q : Finset (U : Set G.edgeSet), H.IsClique (Q : Set (U : Set G.edgeSet)) →
         Q.card ≤ 10 ∧ (Q.filter fun z => H.degree z = 24).card ≤ 7 ∧
         (∑ z ∈ Q, (1 : ℚ)/(30 - H.degree z)) ≤ 67/42 ∧ (67 : ℚ)/42 < 8/5) := rfl

theorem spec_gate_polytime_strong_20_edge_coloring.{u} :
    ErdosNesetrilDelta4.SpecGate.polytime_strong_20_edge_coloring.{u} =
    (∃ P : RAM.Program, ∃ A k : ℕ,
       ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
         (∀ v, G.degree v ≤ 4) → ∀ f : V ≃ Fin (Fintype.card V),
           ∃ s ≤ A * (Fintype.card V + 1)^k,
             let out := RAM.run P s (RAM.initial G f)
             P.length ≤ out.pc ∧ ∃ c : (conflictGraph G).Coloring (Fin 20),
               ∀ a b : V, ∀ h : G.Adj a b, out.mem (RAM.cell f a b) = (c (site h)).val) := rfl

theorem spec_gate_finite_search_bound.{u} :
    ErdosNesetrilDelta4.SpecGate.finite_search_bound.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
       (∀ v, G.degree v ≤ 4) → NoHubs G → ∀ Q : Finset G.edgeSet,
         (conflictGraph G).IsClique (Q : Set G.edgeSet) → (∀ e ∈ Q, ¬ Triangular e) →
         10 ≤ Q.card → (∑ e ∈ Q, (1 : ℚ) / (6 + (oppositeSites e).card)) ≤ 55/36) := rfl

theorem spec_gate_patch_coefficient :
    ErdosNesetrilDelta4.SpecGate.patch_coefficient =
    (Patch.polynomial.coeff (Finsupp.equivFunOnFinite.symm Patch.powers) = 6) := rfl

theorem verified_bundle.{u} :
    ErdosNesetrilDelta4.SpecGate.erdos_nesetril_delta_four.{u} ∧
    ErdosNesetrilDelta4.SpecGate.pentagon_blowup_sharpness ∧
    ErdosNesetrilDelta4.SpecGate.general_2t_coloring_criterion.{u} ∧
    ErdosNesetrilDelta4.SpecGate.tight_group_isolated_odd_cycle.{u} ∧
    ErdosNesetrilDelta4.SpecGate.triangular_sites_extension.{u} ∧
    ErdosNesetrilDelta4.SpecGate.no_three_common_neighbors.{u} ∧
    ErdosNesetrilDelta4.SpecGate.three_squares_patch.{u} ∧
    ErdosNesetrilDelta4.SpecGate.three_square_list_coloring.{u} ∧
    ErdosNesetrilDelta4.SpecGate.clique_card_and_weight_bound.{u} ∧
    ErdosNesetrilDelta4.SpecGate.polytime_strong_20_edge_coloring.{u} ∧
    ErdosNesetrilDelta4.SpecGate.finite_search_bound.{u} ∧
    ErdosNesetrilDelta4.SpecGate.patch_coefficient :=
  ⟨ErdosNesetrilDelta4.erdos_nesetril_delta_four.{u},
   ErdosNesetrilDelta4.pentagon_blowup_sharpness,
   ErdosNesetrilDelta4.general_2t_coloring_criterion.{u},
   ErdosNesetrilDelta4.tight_group_isolated_odd_cycle.{u},
   ErdosNesetrilDelta4.triangular_sites_extension.{u},
   ErdosNesetrilDelta4.no_three_common_neighbors.{u},
   ErdosNesetrilDelta4.three_squares_patch.{u},
   ErdosNesetrilDelta4.three_square_list_coloring.{u},
   ErdosNesetrilDelta4.clique_card_and_weight_bound.{u},
   ErdosNesetrilDelta4.polytime_strong_20_edge_coloring.{u},
   ErdosNesetrilDelta4.finite_search_bound.{u},
   ErdosNesetrilDelta4.patch_coefficient⟩

end ErdosNesetrilDelta4.Audit

#print axioms ErdosNesetrilDelta4.erdos_nesetril_delta_four
#print axioms ErdosNesetrilDelta4.pentagon_blowup_sharpness
#print axioms ErdosNesetrilDelta4.general_2t_coloring_criterion
#print axioms ErdosNesetrilDelta4.tight_group_isolated_odd_cycle
#print axioms ErdosNesetrilDelta4.triangular_sites_extension
#print axioms ErdosNesetrilDelta4.no_three_common_neighbors
#print axioms ErdosNesetrilDelta4.three_squares_patch
#print axioms ErdosNesetrilDelta4.three_square_list_coloring
#print axioms ErdosNesetrilDelta4.clique_card_and_weight_bound
#print axioms ErdosNesetrilDelta4.polytime_strong_20_edge_coloring
#print axioms ErdosNesetrilDelta4.finite_search_bound
#print axioms ErdosNesetrilDelta4.patch_coefficient
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_erdos_nesetril_delta_four
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_pentagon_blowup_sharpness
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_general_2t_coloring_criterion
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_tight_group_isolated_odd_cycle
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_triangular_sites_extension
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_no_three_common_neighbors
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_three_squares_patch
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_three_square_list_coloring
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_clique_card_and_weight_bound
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_polytime_strong_20_edge_coloring
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_finite_search_bound
#print axioms ErdosNesetrilDelta4.Audit.spec_gate_patch_coefficient
#print axioms ErdosNesetrilDelta4.Audit.verified_bundle

#print axioms ErdosNesetrilDelta4.Census.expand
#print axioms ErdosNesetrilDelta4.Census.transfer
#print axioms ErdosNesetrilDelta4.Census.support_weight
#print axioms ErdosNesetrilDelta4.Census.stuck_impossible
#print axioms ErdosNesetrilDelta4.Construct.algorithm
#print axioms ErdosNesetrilDelta4.Appendix.EqualityCase.witness
#print axioms ErdosNesetrilDelta4.Appendix.Obstruction.small
#print axioms ErdosNesetrilDelta4.Appendix.has_completion
#print axioms ErdosNesetrilDelta4.Appendix.capacity
#print axioms ErdosNesetrilDelta4.Patch.Frame.algebraic_lists
#print axioms ErdosNesetrilDelta4.Patch.Grid.ninety_six
#print axioms ErdosNesetrilDelta4.Patch.Grid.integer_sum
#print axioms ErdosNesetrilDelta4.Patch.Grid.coefficient_by_grid
#print axioms ErdosNesetrilDelta4.Appendix.endpoint_bound
#print axioms ErdosNesetrilDelta4.Appendix.checkLeaf_exact
#print axioms ErdosNesetrilDelta4.Appendix.finite_failure
