module

public import ErdosNesetrilDelta4.Computation
public import ErdosNesetrilDelta4.PatchPolynomial
public import ErdosNesetrilDelta4.Pentagon

@[expose] public section

namespace ErdosNesetrilDelta4.SpecGate

open SimpleGraph Finset
open scoped Classical

def erdos_nesetril_delta_four.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v, G.degree v ≤ 4) → Nonempty ((conflictGraph G).Coloring (Fin 20))

def pentagon_blowup_sharpness : Prop :=
  Fintype.card (Fin 5 × Fin 2) = 10 ∧
  (∀ v, pentagonBlowup.degree v = 4) ∧
  Fintype.card pentagonBlowup.edgeSet = 20 ∧
  Pairwise (conflictGraph pentagonBlowup).Adj ∧
  (∀ k : ℕ, k < 20 → IsEmpty ((conflictGraph pentagonBlowup).Coloring (Fin k))) ∧
  Nonempty ((conflictGraph pentagonBlowup).Coloring (Fin 20))

def general_2t_coloring_criterion.{u} : Prop :=
  ∀ {W : Type u} [Fintype W] [DecidableEq W] (t : ℕ), 1 ≤ t →
    ∀ D : SimpleGraph W, (∀ z, D.degree z < 3*t) →
      (∀ Q : Finset W, D.IsClique (Q : Set W) →
        (∑ z ∈ Q, (1 : ℚ) / (3 * (t : ℚ) - D.degree z)) ≤ 8/5) →
      Nonempty (D.Coloring (Fin (2*t)))

def tight_group_isolated_odd_cycle.{u} : Prop :=
  ∀ {W : Type u} [Fintype W] [DecidableEq W] (D : SimpleGraph W)
    (t : ℕ) (U : Finset W) (x : W) (B : Fin t → Finset W) (i : Fin t),
    1 ≤ t → (¬ ∃ c : W → Fin (2*t), ProperOn D U c) → Optimal D U x B →
    (contacts D (B i) x).card = 2 →
    ∃ P : Finset W, Tight D x (B i) P ∧
      Piece D (insert x (B i)) (insert x P) ∧ OddCircuit D (insert x P) ∧
      ∀ y ∈ insert x P, Optimal D U y (rotated B i x y) ∧
        potential D (rotated B i x y) = potential D B ∧
        Tight D y (rotated B i x y i) ((insert x P).erase y)

def triangular_sites_extension.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v, G.degree v ≤ 4) →
    ∀ c : ((conflictGraph G).induce {e | ¬ Triangular e}).Coloring (Fin 20),
      ∃ d : (conflictGraph G).Coloring (Fin 20),
        ∀ e : {e : G.edgeSet | ¬ Triangular e}, d e.val = c e

def no_three_common_neighbors.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V), MinimalHost G →
    ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2

def three_squares_patch.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V), MinimalHost G →
    ∀ v : V, ∀ a b c : G.neighborSet v, (squareGraph G v).Adj a b →
      (squareGraph G v).Adj a c → ¬ (squareGraph G v).Adj b c

def three_square_list_coloring.{u} : Prop :=
  ∀ {W : Type u} [DecidableEq W] (D : SimpleGraph W) (T H : Finset W)
    (M : Finset (W × W)) (L : W → Finset (Fin 20)), MissingPairs D T H M →
    M.card = 3 → (∀ z ∈ T, 5 ≤ (L z).card) → (∀ z ∈ H, 7 ≤ (L z).card) →
    ∃ c : W → Fin 20, ProperOn D T c ∧ ∀ z ∈ T, c z ∈ L z

def clique_card_and_weight_bound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset G.edgeSet),
    (∀ v, G.degree v = 4) → Active G U → NoHubs G → NoPatch G →
    let H := (conflictGraph G).induce (U : Set G.edgeSet)
    ∀ Q : Finset (U : Set G.edgeSet), H.IsClique (Q : Set (U : Set G.edgeSet)) →
      Q.card ≤ 10 ∧ (Q.filter fun z => H.degree z = 24).card ≤ 7 ∧
      (∑ z ∈ Q, (1 : ℚ)/(30 - H.degree z)) ≤ 67/42 ∧ (67 : ℚ)/42 < 8/5

def polytime_strong_20_edge_coloring.{u} : Prop :=
  ∃ P : RAM.Program, ∃ A k : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ 4) → ∀ f : V ≃ Fin (Fintype.card V),
        ∃ s ≤ A * (Fintype.card V + 1)^k,
          let out := RAM.run P s (RAM.initial G f)
          P.length ≤ out.pc ∧ ∃ c : (conflictGraph G).Coloring (Fin 20),
            ∀ a b : V, ∀ h : G.Adj a b, out.mem (RAM.cell f a b) = (c (site h)).val

def finite_search_bound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v, G.degree v ≤ 4) → NoHubs G → ∀ Q : Finset G.edgeSet,
      (conflictGraph G).IsClique (Q : Set G.edgeSet) → (∀ e ∈ Q, ¬ Triangular e) →
      10 ≤ Q.card → (∑ e ∈ Q, (1 : ℚ) / (6 + (oppositeSites e).card)) ≤ 55/36

def patch_coefficient : Prop :=
  Patch.polynomial.coeff (Finsupp.equivFunOnFinite.symm Patch.powers) = 6

end ErdosNesetrilDelta4.SpecGate
