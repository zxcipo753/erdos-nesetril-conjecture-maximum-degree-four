module

public import ErdosNesetrilDelta4.Coefficient
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

namespace ErdosNesetrilDelta4.Patch

open Finset MvPolynomial

lemma leading : polynomial.coeff (expVec powers) ≠ 0 := by
  rw [coefficient_proof]
  norm_num

lemma total_degree : polynomial.totalDegree = (expVec powers).degree := by
  apply le_antisymm
  · rw [Finsupp.degree_eq_sum]
    simp only [expVec_apply,exponent_sum]
    unfold polynomial
    refine (totalDegree_finsetProd factors _).trans ?_
    calc
      _ ≤ ∑ _e ∈ factors, (1 : ℕ) := by
        refine sum_le_sum fun e _ => (totalDegree_sub _ _).trans ?_
        rw [totalDegree_X,totalDegree_X,max_self]
      _ = 42 := by simp [factor_count]
  · exact le_totalDegree (MvPolynomial.mem_support_iff.mpr leading)

theorem evaluation (L : Fin 10 → Finset ℚ) (hl : ∀ i, powers i < (L i).card) :
    ∃ s : Fin 10 → ℚ, (∀ i, s i ∈ L i) ∧ ∀ i j, i < j → cross i j → s i ≠ s j := by
  obtain ⟨s,hs,hp⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    polynomial (expVec powers) leading total_degree L hl
  refine ⟨s,hs,?_⟩
  rw [polynomial,_root_.map_prod,Finset.prod_ne_zero_iff] at hp
  intro i j hij hcross he
  have h := hp (i,j) (mem_filter.mpr ⟨mem_univ _,hij,hcross⟩)
  rw [map_sub,eval_X,eval_X] at h
  exact h (sub_eq_zero.mpr he.symm)

def encode (a : Palette) : ℚ := a.val

lemma encode_inj : Function.Injective encode := by
  intro i j h
  apply Fin.ext
  unfold encode at h
  exact_mod_cast h

theorem lists (L : Fin 10 → Finset Palette)
    (hl : ∀ i, (if i.val < 3 then 7 else 5) ≤ (L i).card) :
    ∃ s : Fin 10 → Palette, (∀ i, s i ∈ L i) ∧ ∀ i j, i < j → cross i j → s i ≠ s j := by
  have p (i : Fin 10) : powers i < (if i.val < 3 then 7 else 5) := by
    fin_cases i <;> decide
  have len (i : Fin 10) : powers i < ((L i).image encode).card := by
    rw [card_image_of_injective _ encode_inj]
    exact (p i).trans_le (hl i)
  obtain ⟨r,hr,hn⟩ := evaluation (fun i => (L i).image encode) len
  have pick (i : Fin 10) : ∃ c ∈ L i, encode c = r i := mem_image.mp (hr i)
  let s : Fin 10 → Palette := fun i => (pick i).choose
  have eq (i : Fin 10) : encode (s i) = r i := (pick i).choose_spec.2
  refine ⟨s,fun i => (pick i).choose_spec.1,?_⟩
  intro i j hij hc he
  apply hn i j hij hc
  rw [← eq,← eq,he]

variable {V : Type*} {G : SimpleGraph V} {p : Fin 8 → V}

/-- A second list proof for the actual labelled sites of the patch. -/
theorem Frame.algebraic_lists (h : Frame G p) (L : G.edgeSet → Finset Palette)
    (hl : ∀ i, (if i.val < 3 then 7 else 5) ≤ (L (h.e i)).card) :
    ∃ s : Fin 10 → Palette, (∀ i, s i ∈ L (h.e i)) ∧
      ∀ i j, (conflictGraph G).Adj (h.e i) (h.e j) → s i ≠ s j := by
  obtain ⟨s,hs,hneq⟩ := lists (fun i => L (h.e i)) hl
  refine ⟨s,hs,?_⟩
  intro i j hadj
  obtain ⟨hne,hc⟩ := (h.conflict i j).mp hadj
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact hneq i j hij hc
  · exact (hneq j i hji ((h.conflict j i).mp hadj.symm).2).symm

end ErdosNesetrilDelta4.Patch
