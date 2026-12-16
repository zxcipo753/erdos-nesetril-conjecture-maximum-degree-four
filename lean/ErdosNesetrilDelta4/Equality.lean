module

public import ErdosNesetrilDelta4.SquareCounts
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.EqualityCase

open Finset SimpleGraph

/-- The order of the rows is v, a, the three b's, the three P's and the three Q's. -/
def row : Fin 11 → Finset (Fin 11) :=
  ![{1,2,3,4}, {0,5,6,7}, {0,5,9,10}, {0,6,8,10}, {0,7,8,9},
    {1,2,8,9}, {1,3,9,10}, {1,4,8,10}, {3,4,5,7}, {2,4,5,6}, {2,3,6,7}]

def ends : Fin 13 → Fin 11 × Fin 11 :=
  ![(0,1), (0,2), (0,3), (0,4), (1,5), (1,6), (1,7),
    (3,8), (4,9), (2,10), (5,8), (6,9), (7,10)]

lemma symmetric_row (x : Fin 11) : ∀ y, y ∈ row x → x ∈ row y := by
  fin_cases x <;> decide

def host : SimpleGraph (Fin 11) where
  Adj x y := y ∈ row x
  symm := ⟨symmetric_row⟩
  loopless := ⟨by intro x; fin_cases x <;> decide⟩

instance : DecidableRel host.Adj :=
  fun x y => inferInstanceAs (Decidable (y ∈ row x))

lemma neighbors (x : Fin 11) : host.neighborFinset x = row x := by
  ext y
  rw [mem_neighborFinset]
  rfl

theorem quartic (x : Fin 11) : host.degree x = 4 := by
  rw [← card_neighborFinset_eq_degree,neighbors]
  fin_cases x <;> decide

lemma overlap (x : Fin 11) : ∀ y, x ≠ y → (row x ∩ row y).card ≤ 2 := by
  fin_cases x <;> decide

theorem hubs : NoHubs host := by
  intro x y hxy
  rw [neighbors,neighbors]
  exact overlap x y hxy

lemma live (i : Fin 13) : host.Adj (ends i).1 (ends i).2 := by
  change (ends i).2 ∈ row (ends i).1
  fin_cases i <;> decide

def mark (i : Fin 13) : host.edgeSet := site (live i)

def marked : Finset host.edgeSet := univ.image mark

lemma mark_injective : Function.Injective mark := by
  have uniq (i : Fin 13) : ∀ j, ((ends i).1 = (ends j).1 ∧ (ends i).2 = (ends j).2) ∨
      ((ends i).1 = (ends j).2 ∧ (ends i).2 = (ends j).1) → i = j := by
    fin_cases i <;> decide
  intro i j he
  exact uniq i j (site_eq_iff.mp he)

theorem size : marked.card = 13 := by
  rw [marked,card_image_of_injective _ mark_injective,card_univ,Fintype.card_fin]

lemma clean (i : Fin 13) : ¬ Triangular (mark i) := by
  have hempty : row (ends i).1 ∩ row (ends i).2 = ∅ := by
    fin_cases i <;> decide
  intro h
  obtain ⟨x,hx,hy⟩ := triangular_iff.mp h
  have hx' : x ∈ row (ends i).1 ∩ row (ends i).2 := mem_inter.mpr ⟨hx,hy⟩
  rw [hempty] at hx'
  exact notMem_empty _ hx'

lemma connector (i : Fin 13) : ∀ j,
    (ends j).1 ∈ row (ends i).1 ∨ (ends j).2 ∈ row (ends i).1 ∨
    (ends j).1 ∈ row (ends i).2 ∨ (ends j).2 ∈ row (ends i).2 := by
  fin_cases i <;> decide

theorem clique : (conflictGraph host).IsClique (marked : Set host.edgeSet) := by
  intro e he f hf hne
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  refine ⟨hne,?_⟩
  rcases connector i j with h|h|h|h
  · exact ⟨_,Sym2.mem_mk_left _ _,_,Sym2.mem_mk_left _ _,Or.inr h⟩
  · exact ⟨_,Sym2.mem_mk_left _ _,_,Sym2.mem_mk_right _ _,Or.inr h⟩
  · exact ⟨_,Sym2.mem_mk_right _ _,_,Sym2.mem_mk_left _ _,Or.inr h⟩
  · exact ⟨_,Sym2.mem_mk_right _ _,_,Sym2.mem_mk_right _ _,Or.inr h⟩

theorem squares (i : Fin 13) :
    (oppositeSites (mark i)).card = if i.val < 7 then 3 else 2 := by
  rw [mark,count_exact hubs (clean i),countAt]
  simp only [neighbors]
  fin_cases i <;> decide

theorem attained : score marked = 55/36 := by
  rw [score,marked,sum_image mark_injective.injOn]
  simp only [squares]
  norm_num [Fin.sum_univ_succ]

theorem witness :
    (∀ x, host.degree x = 4) ∧ NoHubs host ∧
    (conflictGraph host).IsClique (marked : Set host.edgeSet) ∧
    (∀ e ∈ marked, ¬Triangular e) ∧ marked.card = 13 ∧ score marked = 55/36 := by
  refine ⟨quartic,hubs,clique,?_,size,attained⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact clean i

end ErdosNesetrilDelta4.Appendix.EqualityCase
