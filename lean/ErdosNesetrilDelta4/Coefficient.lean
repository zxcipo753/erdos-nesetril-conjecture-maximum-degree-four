module

public import ErdosNesetrilDelta4.Orders

@[expose] public section

namespace ErdosNesetrilDelta4.Patch

open Finset MvPolynomial

noncomputable def entry (a b c d e f : ℕ) : Fin 10 →₀ ℕ :=
  expVec ![6,5,4,3,a,b,c,d,e,f]

lemma step4 (c d e f : ℕ) (p : Poly) :
    p.coeff (entry 4 4 c d e f) =
      ∑ r ∈ range 5, (p * difference 4 5).coeff (entry r (9-r) c d e f) := by
  refine restore_factor 4 5 p (fun u v => entry u v c d e f) ?_ ?_ ?_ 4 4
  · intro s
    rfl
  · intro r s
    ext k
    fin_cases k <;> simp [entry,expVec_apply]
  · intro r s
    ext k
    fin_cases k <;> simp [entry,expVec_apply]

lemma step6 (a b e f : ℕ) (p : Poly) :
    p.coeff (entry a b 4 4 e f) =
      ∑ r ∈ range 5, (p * difference 6 7).coeff (entry a b r (9-r) e f) := by
  refine restore_factor 6 7 p (fun u v => entry a b u v e f) ?_ ?_ ?_ 4 4
  · intro s
    rfl
  · intro r s
    ext k
    fin_cases k <;> simp [entry,expVec_apply]
  · intro r s
    ext k
    fin_cases k <;> simp [entry,expVec_apply]

lemma step8 (a b c d : ℕ) (p : Poly) :
    p.coeff (entry a b c d 4 4) =
      ∑ r ∈ range 5, (p * difference 8 9).coeff (entry a b c d r (9-r)) := by
  refine restore_factor 8 9 p (fun u v => entry a b c d u v) ?_ ?_ ?_ 4 4
  · intro s
    rfl
  · intro r s
    ext k
    fin_cases k <;> simp [entry,expVec_apply]
  · intro r s
    ext k
    fin_cases k <;> simp [entry,expVec_apply]

theorem coefficient_proof : polynomial.coeff (expVec powers) = 6 := by
  change polynomial.coeff (entry 4 4 4 4 4 4) = 6
  rw [step4]
  have hs : (∑ a ∈ range 5, ∑ b ∈ range 5, ∑ c ∈ range 5,
      ((if good a b c then 1 else 0 : ℕ) : ℚ)) = 6 := by
    have h6 : ((∑ a ∈ range 5, ∑ b ∈ range 5, ∑ c ∈ range 5,
        (if good a b c then 1 else 0 : ℕ)) : ℚ) = 6 := by exact_mod_cast six_orders
    simpa only [Nat.cast_sum] using h6
  refine Eq.trans ?_ hs
  refine sum_congr rfl fun a ha => ?_
  rw [step6]
  refine sum_congr rfl fun b hb => ?_
  rw [step8]
  refine sum_congr rfl fun c hc => ?_
  have he : entry a (9-a) b (9-b) c (9-c) = expVec (orderVector a b c) := rfl
  rw [det_factorization,he]
  exact coeff_cases a b c (mem_range.mp ha) (mem_range.mp hb) (mem_range.mp hc)

end ErdosNesetrilDelta4.Patch
