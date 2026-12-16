module

public import ErdosNesetrilDelta4.Accounting

@[expose] public section

namespace ErdosNesetrilDelta4.Construct

open Finset SimpleGraph

universe u

/-- The same recursive function handles the smaller vertex types that occur
on deleting a vertex or restricting to a hub exterior. -/
abbrev Solver (N k : ℕ) : Type (u+1) :=
  ∀ {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset G.edgeSet), (∀ v, G.degree v ≤ 4) → Fintype.card V ≤ N →
    level N G U < k → Report N k G U

def advance {N k : ℕ} (recSolver : Solver.{u} N k) : Solver.{u} N (k+1) := by
  intro V _ _ G _ U h hN hk
  have nextLevel {r : ℕ} (hr : r < level N G U) : r < k := by omega
  cases chooseStep h U with
  | peel R lt small extend =>
    let child := recSolver G R h hN (nextLevel (level_peel lt N))
    let c := child.answer
    exact localRecord child (complete c.val (extend _ c.property)) h hN (U \ R).card small
  | remove S small survives =>
    let F := G.induce (S : Set V)
    have hd : ∀ w, F.degree w ≤ 4 := induced_four h S
    have hs : Fintype.card (S : Set V) < Fintype.card V := by
      rw [Fintype.card_subtype]
      simpa using small
    let child := recSolver F univ hd (hs.le.trans hN)
      (nextLevel (level_drop hN F hd (Or.inl hs) U))
    exact localRecord child (retained (le_refl F) U survives child.answer) h hN 0 (by decide)
  | join a b ne missing la lb =>
    let F := addLink G a b ne
    have hd : ∀ v, F.degree v ≤ 4 := addLink_bound ne h la lb
    let child := recSolver F univ hd hN
      (nextLevel (level_drop hN F hd (Or.inr ⟨rfl,more ne missing⟩) U))
    exact localRecord child (enlarged (addLink_le ne) U child.answer) h hN 0 (by decide)
  | hubs p =>
    have hs : Fintype.card (p.outside : Set V) < Fintype.card V := by
      rw [Fintype.card_subtype]
      simpa using p.outside_small
    let child := recSolver p.bridge univ p.bridge_bound (hs.le.trans hN)
      (nextLevel (level_drop hN p.bridge p.bridge_bound (Or.inl hs) U))
    let c := hubReturn p child.answer
    let a : Answer G U := ⟨c.val,c.property.mono (subset_univ _)⟩
    exact localRecord child a h hN (univ \ p.E).card p.local_size
  | stop reg act hn hp =>
    exact lastRecord (terminal reg act hn hp) h hN

def solve (N k : ℕ) : Solver.{u} N k :=
  Nat.rec (motive := Solver.{u} N)
    (by intro V _ _ G _ U _ _ hk; exact (Nat.not_lt_zero _ hk).elim)
    (fun _ ih => advance ih) k

variable {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def run (h : ∀ v, G.degree v ≤ 4) :
    Report (Fintype.card V) ((2*Fintype.card V+1)^3) G univ :=
  solve (Fintype.card V) ((2*Fintype.card V+1)^3) G univ h le_rfl (depth h le_rfl univ)

def coloring (h : ∀ v, G.degree v ≤ 4) : (conflictGraph G).Coloring Palette :=
  let a := (run G h).answer
  Coloring.mk a.val (fun ha => a.property (mem_univ _) (mem_univ _) ha)

theorem algorithm (h : ∀ v, G.degree v ≤ 4) :
    (∀ e f, (conflictGraph G).Adj e f → coloring G h e ≠ coloring G h f) ∧
    (run G h).levels ≤ (2*Fintype.card V + 1)^3 ∧
    (run G h).slots ≤ searchBound (Fintype.card V) := by
  let hr := run G h
  refine ⟨fun _ _ ha => (coloring G h).valid ha,(run G h).height,?_⟩
  exact hr.cost.trans (Nat.mul_le_mul_right _ hr.height)

end ErdosNesetrilDelta4.Construct
