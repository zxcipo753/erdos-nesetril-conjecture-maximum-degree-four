module

public import ErdosNesetrilDelta4.PatchPolynomial
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace ErdosNesetrilDelta4.Patch

open Finset MvPolynomial

abbrev Poly := MvPolynomial (Fin 10) ℚ

noncomputable def detPolyGen (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin n) ℚ))).det

noncomputable def detPoly : Poly := detPolyGen 10

noncomputable def difference (i j : Fin 10) : Poly := X j - X i

lemma det_factorization :
    polynomial * difference 4 5 * difference 6 7 * difference 8 9 = detPoly := by
  let S : Finset (Fin 10 × Fin 10) := univ.filter (fun p => p.1 < p.2)
  let M : Finset (Fin 10 × Fin 10) := {(4,5),(6,7),(8,9)}
  have hs : S = factors ∪ M := by
    ext p
    simp only [S,M,factors,mem_filter,mem_univ,true_and,mem_union,mem_insert,mem_singleton]
    have test : ∀ i j : Fin 10, i < j ↔ (i < j ∧ cross i j) ∨
        (i,j) = (4,5) ∨ (i,j) = (6,7) ∨ (i,j) = (8,9) := by decide +kernel
    exact test p.1 p.2
  have hd : Disjoint factors M := by
    apply disjoint_left.mpr
    intro p hp hm
    simp only [M,mem_insert,mem_singleton] at hm
    have hc := (mem_filter.mp hp).2.2
    rcases hm with rfl | rfl | rfl
    · exact (by decide : ¬ cross 4 5) hc
    · exact (by decide : ¬ cross 6 7) hc
    · exact (by decide : ¬ cross 8 9) hc
  have hprod : (∏ e ∈ S, difference e.1 e.2) = detPoly := by
    rw [detPoly,detPolyGen,Matrix.det_vandermonde]
    exact prod_finset_product' S univ Ioi (by simp [S]) (f := difference)
  rw [← hprod,hs,prod_union hd]
  have hm : (∏ e ∈ M, difference e.1 e.2) =
      difference 4 5 * (difference 6 7 * difference 8 9) := by
    unfold M
    rw [prod_insert (by decide),prod_insert (by decide),prod_singleton]
  rw [hm]
  change polynomial * _ * _ * _ = polynomial * _
  simp only [mul_assoc]

noncomputable def expVecGen {n : ℕ} (v : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm v

noncomputable def expVec (v : Fin 10 → ℕ) : Fin 10 →₀ ℕ := expVecGen v

lemma expVec_apply (v : Fin 10 → ℕ) (i : Fin 10) : expVec v i = v i := rfl

/-- Quotient coefficient extracted by telescoping along one diagonal. -/
lemma restore_factor (i j : Fin 10) (p : Poly) (d : ℕ → ℕ → Fin 10 →₀ ℕ)
    (zero : ∀ s, d 0 s i = 0)
    (left : ∀ r s, d (r+1) s = d r s + Finsupp.single i 1)
    (right : ∀ r s, d r (s+1) = d r s + Finsupp.single j 1)
    (n m : ℕ) :
    p.coeff (d n m) =
      ∑ a ∈ range (n+1), (p * difference i j).coeff (d a (n+m+1-a)) := by
  induction n generalizing m with
  | zero =>
    rw [sum_range_one,Nat.zero_add,Nat.sub_zero,difference,mul_sub,coeff_sub]
    have hz : i ∉ (d 0 (m+1)).support := by rw [Finsupp.mem_support_iff,zero]; simp
    rw [coeff_mul_X' _ i,ite_eq_right hz,sub_zero,right,coeff_mul_X]
  | succ n ih =>
    rw [sum_range_succ]
    have he : n.succ + m + 1 = n + (m+1) + 1 := by omega
    have hm : n.succ + m + 1 - n.succ = m+1 := by omega
    rw [hm,he,← ih (m+1)]
    have hd : (p * difference i j).coeff (d (n+1) (m+1)) =
        p.coeff (d (n+1) m) - p.coeff (d n (m+1)) := by
      rw [difference,mul_sub,coeff_sub]
      congr 1
      · rw [right,coeff_mul_X]
      · rw [left,coeff_mul_X]
    rw [hd]
    ring

private lemma det_expansion_gen {n : ℕ} (v : Fin n → ℕ) :
    (detPolyGen n).coeff (expVecGen v) =
      ∑ σ : Equiv.Perm (Fin n),
        if v = (fun i => (σ i).val) then ((σ.sign : ℤ) : ℚ) else 0 := by
  rw [detPolyGen,expVecGen,← Matrix.det_transpose,Matrix.det_apply',coeff_sum]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply]
  have hcast : (((σ.sign : ℤ) : MvPolynomial (Fin n) ℚ)) = C ((σ.sign : ℤ) : ℚ) := by rw [map_intCast]
  rw [hcast,coeff_C_mul,coeff_prod_X_pow]
  have hv (i : Fin n) : Finsupp.equivFunOnFinite.symm v i = v i := rfl
  have he : Finsupp.equivFunOnFinite.symm v = Finsupp.indicator univ (fun i _ => (σ i).val) ↔
      v = (fun i => (σ i).val) := by
    simp only [Finsupp.ext_iff,hv,Finsupp.indicator_of_mem (mem_univ _),funext_iff]
  simp only [he,mul_ite,mul_one,mul_zero]

private lemma det_repeated_gen {n : ℕ} (v : Fin n → ℕ) {i j : Fin n} (hne : i ≠ j) (he : v i = v j) :
    (detPolyGen n).coeff (expVecGen v) = 0 := by
  rw [det_expansion_gen]
  apply sum_eq_zero
  intro σ _
  apply ite_eq_right
  intro hv
  rw [hv] at he
  exact hne (σ.injective (Fin.ext he))

private lemma det_permutation_gen {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (detPolyGen n).coeff (expVecGen fun i => (σ i).val) = ((σ.sign : ℤ) : ℚ) := by
  rw [det_expansion_gen,sum_eq_single σ]
  · exact ite_eq_left rfl
  · intro τ _ hne
    exact ite_eq_right (fun eq => hne (Equiv.ext fun i => Fin.ext (congrFun eq i).symm))
  · simp

lemma det_repeated (v : Fin 10 → ℕ) {i j : Fin 10} (hne : i ≠ j) (he : v i = v j) :
    detPoly.coeff (expVec v) = 0 := by
  rw [detPoly,expVec]
  exact det_repeated_gen v hne he

lemma det_permutation (σ : Equiv.Perm (Fin 10)) :
    detPoly.coeff (expVec fun i => (σ i).val) = ((σ.sign : ℤ) : ℚ) := by
  rw [detPoly,expVec]
  exact det_permutation_gen σ

end ErdosNesetrilDelta4.Patch
