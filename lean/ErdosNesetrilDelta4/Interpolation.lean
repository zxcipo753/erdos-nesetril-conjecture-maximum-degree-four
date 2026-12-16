module

public import ErdosNesetrilDelta4.AlgebraicPatch
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

namespace ErdosNesetrilDelta4.Interpolation

open Finset

def denominator (S : Finset ℚ) (a : ℚ) : ℚ := ∏ b ∈ S.erase a, (a-b)

lemma coordinate (S : Finset ℚ) (m k : ℕ) (hs : S.card = m+1) (hk : k ≤ m) :
    (∑ a ∈ S, a^k / denominator S a) = if m = k then 1 else 0 := by
  have hd : ((Polynomial.X : Polynomial ℚ)^k).degree < S.card := by
    rw [Polynomial.degree_X_pow,hs]
    exact_mod_cast Nat.lt_succ_of_le hk
  have he := Lagrange.coeff_eq_sum (v := id) (s := S) (fun _ _ _ _ h => h) hd
  rw [Polynomial.coeff_X_pow,hs,Nat.add_sub_cancel] at he
  simpa only [id_eq,Polynomial.eval_pow,Polynomial.eval_X,denominator] using he.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weight (L : ι → Finset ℚ) (s : ι → ℚ) := ∏ i, (denominator (L i) (s i))⁻¹

lemma isolate (L : ι → Finset ℚ) (t d : ι →₀ ℕ) (h : ∀ i, (L i).card = t i + 1)
    (hd : d.degree ≤ t.degree) :
    (∑ s ∈ Fintype.piFinset L, (∏ i, s i ^ d i) * weight L s) =
      if t = d then 1 else 0 := by
  have key : (∑ s ∈ Fintype.piFinset L, (∏ i, s i ^ d i) * weight L s) =
      ∏ i, ∑ a ∈ L i, a^(d i) / denominator (L i) a := by
    rw [prod_univ_sum L (fun i a => a^(d i) / denominator (L i) a)]
    simp only [div_eq_mul_inv,prod_mul_distrib,weight]
  rw [key]
  by_cases he : t = d
  · subst d
    rw [ite_eq_left rfl]
    exact prod_eq_one fun i _ => (coordinate _ _ _ (h i) le_rfl).trans (ite_eq_left rfl)
  rw [ite_eq_right he]
  have hex : ∃ i, d i < t i := by
    by_contra! hn
    rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum] at hd
    have hl : (∑ i, t i) ≤ ∑ i, d i := sum_le_sum fun i _ => hn i
    have eq := (sum_eq_sum_iff_of_le (s := univ) (f := fun i => t i)
      (g := fun i => d i) (fun i _ => hn i)).mp (le_antisymm hl hd)
    exact he (Finsupp.ext fun i => eq i (mem_univ _))
  obtain ⟨i,hi⟩ := hex
  exact prod_eq_zero (mem_univ i)
    ((coordinate _ _ _ (h i) hi.le).trans (ite_eq_right hi.ne.symm))

/-- The product of the one-dimensional functionals annihilates all other
monomials under the total-degree bound. No bound on each exponent is needed. -/
theorem grid (F : MvPolynomial ι ℚ) (L : ι → Finset ℚ) (t : ι →₀ ℕ)
    (h : ∀ i, (L i).card = t i+1) (hd : F.totalDegree ≤ t.degree) :
    (∑ s ∈ Fintype.piFinset L, MvPolynomial.eval s F * weight L s) = F.coeff t := by
  simp only [MvPolynomial.eval_eq',sum_mul,mul_assoc]
  rw [sum_comm]
  have point (d : ι →₀ ℕ) (hm : d ∈ F.support) :
      (∑ s ∈ Fintype.piFinset L, F.coeff d * ((∏ i, s i ^ d i) * weight L s)) =
        F.coeff d * (if t = d then 1 else 0) := by
    rw [← mul_sum,isolate L t d h ((MvPolynomial.le_totalDegree hm).trans hd)]
  rw [sum_congr rfl point,sum_eq_single t]
  · rw [ite_eq_left rfl,mul_one]
  · intro d _ hne
    rw [ite_eq_right hne.symm,mul_zero]
  · intro ht
    have hz : F.coeff t = 0 := by
      by_contra hn
      exact ht (MvPolynomial.mem_support_iff.mpr hn)
    rw [hz,zero_mul]

theorem nonzero (F : MvPolynomial ι ℚ) (L : ι → Finset ℚ) (t : ι →₀ ℕ)
    (h : ∀ i, (L i).card = t i+1) (hd : F.totalDegree ≤ t.degree) (hf : F.coeff t ≠ 0) :
    ∃ s : ι → ℚ, (∀ i, s i ∈ L i) ∧ MvPolynomial.eval s F ≠ 0 := by
  by_contra! hn
  apply hf
  rw [← grid F L t h hd]
  refine sum_eq_zero fun s hs => ?_
  rw [hn s (Fintype.mem_piFinset.mp hs),zero_mul]

open Patch

theorem patch_grid (L : Fin 10 → Finset ℚ) (h : ∀ i, (L i).card = powers i+1) :
    (∑ s ∈ Fintype.piFinset L, MvPolynomial.eval s polynomial * weight L s) = 6 :=
  (grid polynomial L (expVec powers) h total_degree.le).trans coefficient_proof

end ErdosNesetrilDelta4.Interpolation
