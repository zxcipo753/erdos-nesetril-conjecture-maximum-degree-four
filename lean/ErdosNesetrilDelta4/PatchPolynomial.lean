module

public import ErdosNesetrilDelta4.Patch
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

namespace ErdosNesetrilDelta4.Patch

open Finset MvPolynomial

def powers : Fin 10 → ℕ := ![6,5,4,3,4,4,4,4,4,4]

def factors : Finset (Fin 10 × Fin 10) :=
  univ.filter fun e => e.1 < e.2 ∧ cross e.1 e.2

noncomputable def polynomial : MvPolynomial (Fin 10) ℚ :=
  ∏ e ∈ factors, (X e.2 - X e.1)

theorem exponent_sum : (∑ i, powers i) = 42 := by decide

theorem factor_count : factors.card = 42 := by decide +kernel

theorem grid_quotient :
    (14265760717209600 : ℚ) / 2377626786201600 = 6 := by norm_num

end ErdosNesetrilDelta4.Patch
