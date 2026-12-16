module

public import ErdosNesetrilDelta4.Vandermonde

@[expose] public section

namespace ErdosNesetrilDelta4.Patch

open Finset MvPolynomial

def orderVector (a b c : ℕ) : Fin 10 → ℕ := ![6,5,4,3,a,9-a,b,9-b,c,9-c]

def good (a b c : ℕ) : Prop :=
  a < 3 ∧ b < 3 ∧ c < 3 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

instance (a b c : ℕ) : Decidable (good a b c) := by unfold good; infer_instance

def perm012 : Equiv.Perm (Fin 10) where
  toFun := ![6,5,4,3,0,9,1,8,2,7]
  invFun := ![4,6,8,3,2,1,0,9,7,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma coeff_perm012 : detPoly.coeff (expVec (orderVector 0 1 2)) = 1 := by
  have hv : orderVector 0 1 2 = (fun i => (perm012 i).val) := by
    funext i
    fin_cases i <;> rfl
  have hs : perm012.sign = 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    decide +kernel
  rw [hv,det_permutation,hs]
  norm_num

def perm021 : Equiv.Perm (Fin 10) where
  toFun := ![6,5,4,3,0,9,2,7,1,8]
  invFun := ![4,8,6,3,2,1,0,7,9,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma coeff_perm021 : detPoly.coeff (expVec (orderVector 0 2 1)) = 1 := by
  have hv : orderVector 0 2 1 = (fun i => (perm021 i).val) := by
    funext i
    fin_cases i <;> rfl
  have hs : perm021.sign = 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    decide +kernel
  rw [hv,det_permutation,hs]
  norm_num

def perm102 : Equiv.Perm (Fin 10) where
  toFun := ![6,5,4,3,1,8,0,9,2,7]
  invFun := ![6,4,8,3,2,1,0,9,5,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma coeff_perm102 : detPoly.coeff (expVec (orderVector 1 0 2)) = 1 := by
  have hv : orderVector 1 0 2 = (fun i => (perm102 i).val) := by
    funext i
    fin_cases i <;> rfl
  have hs : perm102.sign = 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    decide +kernel
  rw [hv,det_permutation,hs]
  norm_num

def perm120 : Equiv.Perm (Fin 10) where
  toFun := ![6,5,4,3,1,8,2,7,0,9]
  invFun := ![8,4,6,3,2,1,0,7,5,9]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma coeff_perm120 : detPoly.coeff (expVec (orderVector 1 2 0)) = 1 := by
  have hv : orderVector 1 2 0 = (fun i => (perm120 i).val) := by
    funext i
    fin_cases i <;> rfl
  have hs : perm120.sign = 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    decide +kernel
  rw [hv,det_permutation,hs]
  norm_num

def perm201 : Equiv.Perm (Fin 10) where
  toFun := ![6,5,4,3,2,7,0,9,1,8]
  invFun := ![6,8,4,3,2,1,0,5,9,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma coeff_perm201 : detPoly.coeff (expVec (orderVector 2 0 1)) = 1 := by
  have hv : orderVector 2 0 1 = (fun i => (perm201 i).val) := by
    funext i
    fin_cases i <;> rfl
  have hs : perm201.sign = 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    decide +kernel
  rw [hv,det_permutation,hs]
  norm_num

def perm210 : Equiv.Perm (Fin 10) where
  toFun := ![6,5,4,3,2,7,1,8,0,9]
  invFun := ![8,6,4,3,2,1,0,5,7,9]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma coeff_perm210 : detPoly.coeff (expVec (orderVector 2 1 0)) = 1 := by
  have hv : orderVector 2 1 0 = (fun i => (perm210 i).val) := by
    funext i
    fin_cases i <;> rfl
  have hs : perm210.sign = 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    decide +kernel
  rw [hv,det_permutation,hs]
  norm_num

lemma coeff_cases (a b c : ℕ) (ha : a < 5) (hb : b < 5) (hc : c < 5) :
    detPoly.coeff (expVec (orderVector a b c)) = ((if good a b c then 1 else 0 : ℕ) : ℚ) := by
  by_cases h : good a b c
  · rw [ite_eq_left h,Nat.cast_one]
    unfold good at h
    have cases' :
        (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
        (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
        (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by omega
    rcases cases' with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact coeff_perm012
    · exact coeff_perm021
    · exact coeff_perm102
    · exact coeff_perm120
    · exact coeff_perm201
    · exact coeff_perm210
  · rw [ite_eq_right h,Nat.cast_zero]
    unfold good at h
    have bad : a = 3 ∨ a = 4 ∨ b = 3 ∨ b = 4 ∨ c = 3 ∨ c = 4 ∨ a = b ∨ a = c ∨ b = c := by
      omega
    rcases bad with e | e | e | e | e | e | e | e | e
    · exact det_repeated _ (i := 4) (j := 3) (by decide) e
    · exact det_repeated _ (i := 4) (j := 2) (by decide) e
    · exact det_repeated _ (i := 6) (j := 3) (by decide) e
    · exact det_repeated _ (i := 6) (j := 2) (by decide) e
    · exact det_repeated _ (i := 8) (j := 3) (by decide) e
    · exact det_repeated _ (i := 8) (j := 2) (by decide) e
    · exact det_repeated _ (i := 4) (j := 6) (by decide) e
    · exact det_repeated _ (i := 4) (j := 8) (by decide) e
    · exact det_repeated _ (i := 6) (j := 8) (by decide) e

theorem six_orders :
    (∑ a ∈ range 5, ∑ b ∈ range 5, ∑ c ∈ range 5,
      (if good a b c then 1 else 0 : ℕ)) = 6 := by decide +kernel

end ErdosNesetrilDelta4.Patch
