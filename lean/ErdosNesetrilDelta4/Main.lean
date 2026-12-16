module

public import ErdosNesetrilDelta4.SpecGate
public import ErdosNesetrilDelta4.GridEvaluation
public import ErdosNesetrilDelta4.Equality
public import ErdosNesetrilDelta4.HostSolver
public import ErdosNesetrilDelta4.Certificate
public import ErdosNesetrilDelta4.RAMTheorem

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

theorem erdos_nesetril_delta_four.{u} : ErdosNesetrilDelta4.SpecGate.erdos_nesetril_delta_four.{u} := by
  intro V _ _ G h
  exact strong_proof h

theorem pentagon_blowup_sharpness : ErdosNesetrilDelta4.SpecGate.pentagon_blowup_sharpness :=
  ⟨pentagon_order, pentagon_degree, pentagon_size, pentagon_pairwise, pentagon_lower, pentagon_upper⟩

theorem general_2t_coloring_criterion.{u} : ErdosNesetrilDelta4.SpecGate.general_2t_coloring_criterion.{u} := by
  intro W _ _ t ht D hd hcl
  exact criterion_proof ht hd hcl

theorem tight_group_isolated_odd_cycle.{u} : ErdosNesetrilDelta4.SpecGate.tight_group_isolated_odd_cycle.{u} := by
  intro W _ _ D t U x B i ht hn h hd
  obtain ⟨P,hp⟩ := h.toState.has_path ht hn hd
  exact ⟨P,hp,optimal_rotation h ht hn hp⟩

theorem triangular_sites_extension.{u} : ErdosNesetrilDelta4.SpecGate.triangular_sites_extension.{u} := by
  intro V _ _ G h c
  exact extend_nontriangular h c

theorem three_square_list_coloring.{u} : ErdosNesetrilDelta4.SpecGate.three_square_list_coloring.{u} := by
  intro W _ D T H M L hp hm hlow hhigh
  exact hp.color L (by rw [hm]; exact hlow) (by rw [hm]; exact hhigh)

theorem patch_coefficient : ErdosNesetrilDelta4.SpecGate.patch_coefficient :=
  Patch.coefficient_proof

theorem no_three_common_neighbors.{u} : ErdosNesetrilDelta4.SpecGate.no_three_common_neighbors.{u} := by
  intro V _ _ G m
  exact Hub.exclusion m

theorem three_squares_patch.{u} : ErdosNesetrilDelta4.SpecGate.three_squares_patch.{u} := by
  intro V _ _ G m v a b c hab hac hbc
  obtain ⟨U,hU⟩ := m.critical
  have link (i j : G.neighborSet v) (h : (squareGraph G v).Adj i j) :
      SquareLink G v i j :=
    ⟨fun heq => h.1 (Subtype.ext heq),i.property,j.property,h.2⟩
  exact patch_exclusion hU (m.regular hU.toActive) (Hub.exclusion m) v a b c
    (link a b hab) (link a c hac) (link b c hbc)

theorem clique_card_and_weight_bound.{u} : ErdosNesetrilDelta4.SpecGate.clique_card_and_weight_bound.{u} := by
  intro V _ _ G U hr a hn hp
  exact active_weight hr a hn hp

theorem polytime_strong_20_edge_coloring.{u} : ErdosNesetrilDelta4.SpecGate.polytime_strong_20_edge_coloring.{u} :=
  RAM.Matrix.program.{u}

theorem finite_search_bound.{u} : ErdosNesetrilDelta4.SpecGate.finite_search_bound.{u} := by
  intro V _ _ G hd hn Q hq ht hs
  exact le_of_not_gt fun hw => Appendix.Tree.impossible
    (G := G) (Q := Q) ⟨hd,hn,hq,ht,hs,hw⟩

end ErdosNesetrilDelta4
