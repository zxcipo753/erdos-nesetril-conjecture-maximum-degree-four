module

public import ErdosNesetrilDelta4.Conflict

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset

abbrev PentagonVertex := Fin 5 × Fin 2

/-- Consecutive indices in the five-cycle. -/
def consecutive (i j : Fin 5) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
  (i.val = 4 ∧ j.val = 0) ∨ (j.val = 4 ∧ i.val = 0)

instance (i j : Fin 5) : Decidable (consecutive i j) := by
  unfold consecutive
  infer_instance

def pentagonBlowup : SimpleGraph PentagonVertex where
  Adj x y := consecutive x.1 y.1
  symm := ⟨by
    intro x y h
    unfold consecutive at *
    tauto⟩
  loopless := ⟨by
    intro x h
    unfold consecutive at h
    omega⟩

instance : DecidableRel pentagonBlowup.Adj :=
  fun x y => inferInstanceAs (Decidable (consecutive x.1 y.1))

lemma pentagon_order : Fintype.card PentagonVertex = 10 := by
  simp [PentagonVertex]

lemma pentagon_degree (v : PentagonVertex) : pentagonBlowup.degree v = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  change ((univ : Finset PentagonVertex).filter (fun w => consecutive v.1 w.1)).card = 4
  have h : ∀ i : Fin 5, ((univ : Finset PentagonVertex).filter
      (fun w => consecutive i w.1)).card = 4 := by decide
  exact h v.1

lemma pentagon_size : Fintype.card pentagonBlowup.edgeSet = 20 := by
  have h := pentagonBlowup.sum_degrees_eq_twice_card_edges
  rw [sum_const_nat (m := 4) (fun v _ => pentagon_degree v), card_univ,
    pentagon_order, SimpleGraph.edgeFinset_card] at h
  omega

/-- A pair of links always has a cross adjacency between its ends.
Only five indices are relevant, even though each fiber has two vertices. -/
lemma link_connector (a b c d : Fin 5) (h : consecutive a b) (k : consecutive c d) :
    consecutive a c ∨ consecutive a d ∨ consecutive b c ∨ consecutive b d := by
  revert a b c d h k
  decide

lemma pentagon_pairwise : Pairwise (conflictGraph pentagonBlowup).Adj := by
  intro e f h
  obtain ⟨a, b, hab, rfl⟩ := site_cases e
  obtain ⟨c, d, hcd, rfl⟩ := site_cases f
  refine ⟨h, ?_⟩
  rcases link_connector a.1 b.1 c.1 d.1 hab hcd with hac | had | hbc | hbd
  · exact ⟨a, Sym2.mem_mk_left _ _, c, Sym2.mem_mk_left _ _, .inr hac⟩
  · exact ⟨a, Sym2.mem_mk_left _ _, d, Sym2.mem_mk_right _ _, .inr had⟩
  · exact ⟨b, Sym2.mem_mk_right _ _, c, Sym2.mem_mk_left _ _, .inr hbc⟩
  · exact ⟨b, Sym2.mem_mk_right _ _, d, Sym2.mem_mk_right _ _, .inr hbd⟩

theorem pentagon_lower (k : ℕ) (hk : k < 20) :
    IsEmpty ((conflictGraph pentagonBlowup).Coloring (Fin k)) := by
  constructor
  intro c
  have hinj : Function.Injective c := by
    intro e f he
    by_contra h
    exact c.valid (pentagon_pairwise h) he
  have h := Fintype.card_le_of_injective c hinj
  rw [pentagon_size, Fintype.card_fin] at h
  exact (Nat.not_le.mpr hk) h

theorem pentagon_upper :
    Nonempty ((conflictGraph pentagonBlowup).Coloring (Fin 20)) := by
  let e := Fintype.equivFinOfCardEq pentagon_size
  exact ⟨Coloring.mk e (fun h eq => h.ne (e.injective eq))⟩

end ErdosNesetrilDelta4
