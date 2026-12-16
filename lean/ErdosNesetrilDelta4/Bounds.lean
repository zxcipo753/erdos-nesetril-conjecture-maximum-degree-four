module

public import ErdosNesetrilDelta4.Criterion
public import ErdosNesetrilDelta4.Host

@[expose] public section

namespace ErdosNesetrilDelta4

open Finset SimpleGraph
open scoped Classical

variable {W : Type*} {D : SimpleGraph W} {S : Finset W} {t : ℕ}
  {B : Groups W t} {x : W}

/-- Twice the even-tree count is at most the order. -/
lemma bonus_size (D : SimpleGraph W) (S : Finset W) : 2 * bonus D S ≤ S.card := by
  let F := (pieces D S).filter (EvenTreeSize D)
  have h (C : Finset W) (hc : C ∈ F) : 2 ≤ C.card := by
    have hp := card_pos.mpr (mem_pieces.mp (mem_filter.mp hc).1).ne
    have he := Nat.even_iff.mp (mem_filter.mp hc).2.1
    omega
  have hle := sum_le_sum h
  rw [sum_const,smul_eq_mul,mul_comm] at hle
  refine hle.trans ?_
  rw [← card_pieces_sum D S]
  exact sum_le_sum_of_subset (filter_subset _ _)

lemma firstCost_bound [Fintype W] [DecidableRel D.Adj] {d : ℕ} (hd : ∀ v, D.degree v ≤ d)
    (S : Finset W) : firstCost D S ≤ (d / 2 + 1) * S.card := by
  have h : volume D S ≤ ∑ _ ∈ S, d :=
    sum_le_sum fun v _ => (contacts_le_degree D S v).trans (hd v)
  rw [volume_eq,sum_const,smul_eq_mul,mul_comm S.card] at h
  have hd' : d + 1 ≤ 2 * (d / 2 + 1) := by omega
  have hle := Nat.mul_le_mul_right S.card hd'
  rw [add_mul, one_mul, mul_assoc] at hle
  have := bonus_size D S
  unfold firstCost
  omega

lemma State.size [DecidableEq W] (h : State D S x B) :
    (∑ i, (B i).card) + 1 = S.card := by
  have hd : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint B :=
    fun _ _ _ _ he => h.disjoint he
  have he : univ.biUnion B = S.erase x := by
    ext y
    simp only [mem_biUnion,mem_univ,true_and,mem_erase,h.cover]
    have hfree := h.free
    grind
  rw [← card_biUnion hd,he,card_erase_add_one h.hole]

lemma State.cost_bound [Fintype W] [DecidableEq W] [DecidableRel D.Adj]
    (h : State D S x B) {d : ℕ} (hd : ∀ v, D.degree v ≤ d) :
    (potential D B).2 ≤ (potential D B).1 ∧
      (potential D B).1 ≤ (d / 2 + 1) * S.card := by
  constructor
  · unfold potential total firstCost
    dsimp only
    exact sum_le_sum fun _ _ => Nat.le_add_right _ _
  · have hsum := sum_le_sum (s := (univ : Finset (Fin t)))
      (fun i _ => firstCost_bound hd (B i))
    rw [← mul_sum] at hsum
    exact hsum.trans (Nat.mul_le_mul_left _ (by have := h.size; omega))

/-- Encoding of a lexicographically ordered pair bounded in both coordinates. -/
def rank (K : ℕ) (p : ℕ × ℕ) : ℕ := p.1 * (K+1) + p.2

theorem rank_bound {p : ℕ × ℕ} {K : ℕ} (h₁ : p.1 ≤ K) (h₂ : p.2 ≤ K) :
    rank K p < (K+1)^2 := by
  have h := Nat.mul_le_mul_right (K+1) h₁
  rw [rank,pow_two,add_mul K 1,one_mul]
  omega

theorem rank_decrease {p q : ℕ × ℕ} {K : ℕ} (h : q.2 ≤ K)
    (hlt : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) : rank K q < rank K p := by
  unfold rank
  rcases hlt with hlt | ⟨he,hl⟩
  · have hm := Nat.mul_le_mul_right (K+1) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hm
    omega
  · rw [he]
    omega

/-- A nonempty sequence of attempts with strict descent between consecutive attempts. -/
theorem attempts_bound {n K : ℕ} (p : ℕ → ℕ × ℕ)
    (hb : ∀ i ≤ n, (p i).1 ≤ K ∧ (p i).2 ≤ K)
    (hd : ∀ i < n, (p (i+1)).1 < (p i).1 ∨
      ((p (i+1)).1 = (p i).1 ∧ (p (i+1)).2 < (p i).2)) :
    n+1 ≤ (K+1)^2 := by
  have step (j : ℕ) (hj : j ≤ n) : rank K (p j) + j ≤ rank K (p 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := rank_decrease (hb _ hj).2 (hd j hj)
      have := ih (Nat.le_of_succ_le hj)
      omega
  have := step n le_rfl
  have h := rank_bound (hb 0 (Nat.zero_le _)).1 (hb 0 (Nat.zero_le _)).2
  omega

theorem host_edge_bound [Fintype W] [DecidableEq W] [DecidableRel D.Adj]
    (h : ∀ v, D.degree v ≤ 4) : D.edgeFinset.card ≤ 2 * Fintype.card W := by
  have hle := sum_le_sum (s := (univ : Finset W)) (fun v _ => h v)
  rw [sum_degrees_eq_twice_card_edges,sum_const,smul_eq_mul,card_univ] at hle
  omega

theorem host_rank_step {n m n' m' : ℕ} (hm' : m' ≤ 2*n')
    (hd : n' < n ∨ (n' = n ∧ m < m')) :
    rank (2*n) (n',2*n'-m') < rank (2*n) (n,2*n-m) := by
  apply rank_decrease
  · change 2*n'-m' ≤ 2*n
    omega
  · change n' < n ∨ (n' = n ∧ 2*n'-m' < 2*n-m)
    omega

end ErdosNesetrilDelta4
