module

public import ErdosNesetrilDelta4.CallRank
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace ErdosNesetrilDelta4.Construct

open Finset SimpleGraph

universe u

/-- One existence test and one ordered selection for each type of proposal. -/
def proposals (n m : ℕ) := 1 + 2 * (m + n^3 + n + n^2 + n^2 + n^8)

/-- Slots in the two ticket lists at each insertion transition. -/
def insertions (m : ℕ) := 200*m^4*(13*m+1)^2*(m+1)

def layer (N : ℕ) := proposals N (2*N) + 20^16 + insertions (2*N)

def searchBound (N : ℕ) := (2*N+1)^3 * layer N

lemma proposal_mono {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    proposals n m ≤ proposals n' m' := by
  unfold proposals
  gcongr

lemma insertion_mono {m m' : ℕ} (hm : m ≤ m') : insertions m ≤ insertions m' := by
  unfold insertions
  gcongr

theorem ticket_slots (W : Type*) [Fintype W] [LinearOrder W] :
    Search.scanBudget W 24 10 = insertions (Fintype.card W) :=
  Search.quartic_scan_budget W

variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset G.edgeSet} {N k : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem local_slots (T : Finset G.edgeSet) :
    Fintype.card (T → Palette) = 20^T.card := by
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]

def fixedWork (G : SimpleGraph V) [DecidableRel G.Adj] :=
  proposals (Fintype.card V) (Fintype.card G.edgeSet)

lemma layer_ok (h : ∀ v, G.degree v ≤ 4) (hN : Fintype.card V ≤ N) :
    fixedWork G + 20^16 + insertions U.card ≤ layer N := by
  have hm := host_edge_bound h
  rw [edgeFinset_card] at hm
  have hu := sites_le h U
  exact Nat.add_le_add (Nat.add_le_add_right (proposal_mono hN (by omega)) _)
    (insertion_mono (by omega))

/-- Counts of recursive levels and candidate slots are independent of any
compiler or of the implementation cost of the individual graph predicates. -/
structure Report (N k : ℕ) (G : SimpleGraph V) (U : Finset G.edgeSet) where
  answer : Answer G U
  levels : ℕ
  slots : ℕ
  height : levels ≤ k
  cost : slots ≤ levels * layer N

def materialize (a : Answer G U) : Answer G U :=
  letI := siteOrder G
  ⟨Search.cache 0 a.val,by rw [Search.cache_eq]; exact a.property⟩

def record {W : Type u} [Fintype W] [LinearOrder W] {F : SimpleGraph W}
    {R : Finset F.edgeSet} (child : Report N k F R) (a : Answer G U) (charge : ℕ)
    (hc : charge ≤ layer N) : Report N (k+1) G U :=
  ⟨materialize a,child.levels+1,child.slots+charge,Nat.succ_le_succ child.height,by
    rw [Nat.succ_mul]
    exact Nat.add_le_add child.cost hc⟩

def localRecord {W : Type u} [Fintype W] [LinearOrder W] {F : SimpleGraph W}
    {R : Finset F.edgeSet} (child : Report N k F R) (a : Answer G U)
    (h : ∀ v, G.degree v ≤ 4) (hN : Fintype.card V ≤ N)
    (b : ℕ) (hb : b ≤ 16) : Report N (k+1) G U :=
  record child a (fixedWork G + 20^b) (by
    have hl := layer_ok (U := U) h hN
    have he : 20^b ≤ (20 : ℕ)^16 := Nat.pow_le_pow_right (by decide) hb
    omega)

def lastRecord (a : Answer G U) (h : ∀ v, G.degree v ≤ 4) (hN : Fintype.card V ≤ N) :
    Report N (k+1) G U :=
  ⟨materialize a,1,fixedWork G + insertions U.card,by omega,by
    rw [one_mul]
    have := layer_ok (U := U) h hN
    omega⟩

end ErdosNesetrilDelta4.Construct
