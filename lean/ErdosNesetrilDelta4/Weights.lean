module

public import ErdosNesetrilDelta4.Conflict
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ErdosNesetrilDelta4

open Finset SimpleGraph
open scoped Classical

variable {W : Type*}

def reciprocal (t d : ℕ) : ℚ := 1 / (3 * (t : ℚ) - d)

lemma reciprocal_pos {t d : ℕ} (hd : d < 3 * t) : 0 < reciprocal t d := by
  have h : (d : ℚ) < 3 * (t : ℚ) := by exact_mod_cast hd
  exact one_div_pos.mpr (sub_pos.mpr h)

lemma reciprocal_mono {t d e : ℕ} (h : d ≤ e) (he : e < 3 * t) :
    reciprocal t d ≤ reciprocal t e := by
  apply one_div_le_one_div_of_le
  · exact sub_pos.mpr (by exact_mod_cast he)
  · exact sub_le_sub_left (by exact_mod_cast h) _

lemma reciprocal_credit {t d a : ℕ} (hd : d < 3 * t) (ha : 3 * t ≤ d + a) :
    1 ≤ (a : ℚ) * reciprocal t d := by
  have h : (d : ℚ) < 3 * (t : ℚ) := by exact_mod_cast hd
  have h' : 3 * (t : ℚ) ≤ d + (a : ℚ) := by exact_mod_cast ha
  rw [reciprocal, ← mul_div_assoc, mul_one, le_div_iff₀ (sub_pos.mpr h)]
  linarith

lemma weight_inherited [Fintype W] (D : SimpleGraph W) [DecidableRel D.Adj]
    (t : ℕ) (hd : ∀ x, D.degree x < 3 * t) (S Q : Finset W) :
    (∑ x ∈ Q, reciprocal t (contacts D S x).card) ≤
      ∑ x ∈ Q, reciprocal t (D.degree x) :=
  sum_le_sum fun x _ => reciprocal_mono (contacts_le_degree D S x) (hd x)

/-- The degree-24 surcharge is exactly 1/42. -/
theorem weight_profile (d : W → ℕ) (Q : Finset W) (hd : ∀ x ∈ Q, d x ≤ 24) :
    (∑ x ∈ Q, reciprocal 10 (d x)) ≤
      Q.card / (7 : ℚ) + (Q.filter fun x => d x = 24).card / (42 : ℚ) := by
  have point (x : W) (hx : x ∈ Q) :
      reciprocal 10 (d x) ≤ (1 : ℚ)/7 + (if d x = 24 then 1 else 0)/42 := by
    by_cases h : d x = 24
    · norm_num [reciprocal, h]
    · have hx' := hd x hx
      calc
        _ ≤ reciprocal 10 23 := reciprocal_mono (by omega) (by decide)
        _ = _ := by norm_num [reciprocal, h]
  refine (sum_le_sum point).trans_eq ?_
  rw [sum_add_distrib, ← sum_div, ← sum_div, sum_boole, sum_const, nsmul_eq_mul, mul_one]

theorem weight_67_42 (d : W → ℕ) (Q : Finset W) (hd : ∀ x ∈ Q, d x ≤ 24)
    (hq : Q.card ≤ 10) (hf : (Q.filter fun x => d x = 24).card ≤ 7) :
    (∑ x ∈ Q, reciprocal 10 (d x)) ≤ 67 / 42 ∧ (67 : ℚ)/42 < 8/5 := by
  have hq' : (Q.card : ℚ) ≤ 10 := by exact_mod_cast hq
  have hf' : ((Q.filter fun x => d x = 24).card : ℚ) ≤ 7 := by exact_mod_cast hf
  exact ⟨(weight_profile d Q hd).trans (by linarith), by norm_num⟩

lemma square_reciprocal {d s : ℕ} (h : d + s ≤ 24) :
    reciprocal 10 d ≤ (1 : ℚ)/(6 + s) := by
  have h' : (d : ℚ) + s ≤ 24 := by exact_mod_cast h
  apply one_div_le_one_div_of_le (by positivity)
  norm_num
  linarith

lemma sum_memberships [DecidableEq W] {I : Type*} (P : Finset I) (X : I → Finset W)
    (U : Finset W) (h : ∀ i ∈ P, X i ⊆ U) (p : W → ℚ) :
    (∑ x ∈ U, ((P.filter fun i => x ∈ X i).card : ℚ) * p x) =
      ∑ i ∈ P, ∑ x ∈ X i, p x := by
  have aux (x : W) :
      ((P.filter fun i => x ∈ X i).card : ℚ) * p x =
        ∑ i ∈ P, if x ∈ X i then p x else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  have he : (U.filter fun x => x ∈ X i) = X i :=
    Finset.ext fun _ => mem_filter.trans (and_iff_right_of_imp (fun hx => h i hi hx))
  rw [he]

/-- Equation (count) followed by the strict loss of one vertex at the root. -/
theorem expansion_count [DecidableEq W] {I : Type*} (P : Finset I) (X : I → Finset W)
    (U : Finset W) (p : W → ℚ) (r : I → ℕ)
    (h : ∀ i ∈ P, X i ⊆ U)
    (hcredit : ∀ x ∈ U, 1 ≤ ((P.filter fun i => x ∈ X i).card : ℚ) * p x)
    (hroot : U.card = 1 + ∑ i ∈ P, r i) :
    ∃ i ∈ P, (r i : ℚ) < ∑ x ∈ X i, p x := by
  have lo := sum_le_sum hcredit
  rw [sum_memberships P X U h p, sum_const, nsmul_eq_mul, mul_one] at lo
  by_contra! hn
  have hi := lo.trans (sum_le_sum hn)
  have hi' : U.card ≤ ∑ i ∈ P, r i := by exact_mod_cast hi
  omega

lemma sum_contacts_swap (D : SimpleGraph W) (S : Finset W) (p : W → ℚ) :
    (∑ x ∈ S, ∑ y ∈ contacts D S x, p y) =
      ∑ x ∈ S, ((contacts D S x).card : ℚ) * p x := by
  rw [← sum_memberships S (contacts D S) S
    (fun _ _ => filter_subset _ _) p]
  refine sum_congr rfl fun x hx => ?_
  have he : (S.filter fun i => x ∈ contacts D S i) = contacts D S x := by
    ext y
    rw [mem_filter, mem_contacts, mem_contacts, and_iff_right hx, D.adj_comm y x]
  rw [he]

end ErdosNesetrilDelta4
