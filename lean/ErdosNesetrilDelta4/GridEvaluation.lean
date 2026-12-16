module

public import ErdosNesetrilDelta4.GridNumbers
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace ErdosNesetrilDelta4.Patch.Grid

open Finset MvPolynomial Interpolation

def samples (m : ℕ) : Finset ℚ := (range (m+1)).image (Nat.cast : ℕ → ℚ)

lemma sample_card (m : ℕ) : (samples m).card = m+1 := by
  rw [samples,card_image_of_injective _ Nat.cast_injective,card_range]

def listsQ (i : Fin 10) := samples (powers i)

lemma value_inj : Function.Injective value := by
  intro x y he
  funext i
  have h : (x i : ℚ) = y i := congrFun he i
  exact_mod_cast h

lemma grid_image : Fintype.piFinset listsQ = box.image value := by
  ext s
  rw [Fintype.mem_piFinset,mem_image]
  constructor
  · intro h
    have pick (i : Fin 10) : ∃ a ∈ range (powers i+1), (a : ℚ) = s i := mem_image.mp (h i)
    let f := fun i => (pick i).choose
    exact ⟨f,(box_mem f).mpr fun i => Nat.lt_succ_iff.mp (mem_range.mp (pick i).choose_spec.1),
      funext fun i => (pick i).choose_spec.2⟩
  · rintro ⟨f,hf,rfl⟩ i
    exact mem_image.mpr ⟨f i,mem_range.mpr (Nat.lt_succ_iff.mpr ((box_mem f).mp hf i)),rfl⟩

lemma binomial_identity {m a : ℕ} (hl : 3 ≤ m) (hu : m ≤ 6) (ha : a ≤ m) :
    (denominator (samples m) (a : ℚ))⁻¹ = (binomial m a : ℚ) / Nat.factorial m := by
  interval_cases m <;> interval_cases a <;> decide +kernel

lemma weight_identity {s : Point} (hs : s ∈ box) :
    weight listsQ (value s) =
      (↑(∏ i, binomial (powers i) (s i)) : ℚ) / ↑(∏ i, Nat.factorial (powers i)) := by
  have bounds (i : Fin 10) : 3 ≤ powers i ∧ powers i ≤ 6 := by fin_cases i <;> decide
  rw [Int.cast_prod,Nat.cast_prod,← prod_div_distrib]
  exact prod_congr rfl fun i _ =>
    binomial_identity (bounds i).1 (bounds i).2 ((box_mem _).mp hs i)

lemma to_integer {s : Point} (hs : s ∈ box) :
    eval (value s) polynomial * weight listsQ (value s) =
      (numerator s : ℚ) / 2377626786201600 := by
  rw [weight_identity hs,factorial_product,polynomial,_root_.map_prod,numerator,
    Int.cast_mul,Int.cast_prod,Int.cast_prod]
  simp only [map_sub,eval_X,value,Int.cast_sub,Int.cast_natCast,Nat.cast_ofNat]
  ring

theorem weighted_evaluation :
    (∑ x ∈ Fintype.piFinset listsQ, eval x polynomial * weight listsQ x) = 6 := by
  rw [grid_image,sum_image value_inj.injOn]
  have hs : survivors ⊆ box := filter_subset _ _
  rw [← sum_subset hs (by
    intro s hb hn
    have hz : eval (value s) polynomial = 0 := by
      by_contra he
      exact hn (mem_filter.mpr ⟨hb,he⟩)
    rw [hz,zero_mul])]
  have each (s : Point) (h : s ∈ survivors) := to_integer (hs h)
  rw [sum_congr rfl each,← sum_div,← Int.cast_sum,integer_sum]
  norm_num

/-- This upper bound uses just the number of linear factors. -/
lemma degree_bound : polynomial.totalDegree ≤ (expVec powers).degree := by
  rw [Finsupp.degree_eq_sum]
  simp only [expVec_apply,exponent_sum]
  unfold polynomial
  refine (totalDegree_finsetProd factors _).trans ?_
  calc
    _ ≤ ∑ _e ∈ factors, (1 : ℕ) := by
      refine sum_le_sum fun e _ => (totalDegree_sub _ _).trans ?_
      rw [totalDegree_X,totalDegree_X,max_self]
    _ = 42 := by simp [factor_count]

/-- The integer evaluation gives the coefficient independently of the
determinant expansion. -/
theorem coefficient_by_grid : polynomial.coeff (expVec powers) = 6 :=
  (Interpolation.grid polynomial listsQ (expVec powers) (fun i => sample_card (powers i))
    degree_bound).symm.trans weighted_evaluation

end ErdosNesetrilDelta4.Patch.Grid
