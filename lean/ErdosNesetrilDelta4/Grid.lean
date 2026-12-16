module

public import ErdosNesetrilDelta4.Interpolation
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace ErdosNesetrilDelta4.Patch.Grid

open Finset MvPolynomial

/-- Natural coordinates for the integer grid. -/
abbrev Point := Fin 10 → ℕ

def box : Finset Point := Fintype.piFinset fun i => range (powers i + 1)

def value (s : Point) (i : Fin 10) : ℚ := s i

def Proper (s : Point) : Prop := ∀ i j, i ≠ j → cross i j → s i ≠ s j

lemma proper_iff (s : Point) : eval (value s) polynomial ≠ 0 ↔ Proper s := by
  rw [polynomial,_root_.map_prod,prod_ne_zero_iff]
  have sym (i j : Fin 10) : cross i j → cross j i := by
    revert j
    fin_cases i <;> decide
  constructor
  · intro h
    have less (i j : Fin 10) (hi : i < j) (hc : cross i j) : s i ≠ s j := by
      have hn := h (i,j) (mem_filter.mpr ⟨mem_univ _,hi,hc⟩)
      rw [map_sub,eval_X,eval_X] at hn
      intro he
      exact hn (sub_eq_zero.mpr (congrArg (fun n : ℕ => (n : ℚ)) he.symm))
    intro i j hne hc
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact less _ _ hl hc
    · exact (less _ _ hl (sym _ _ hc)).symm
  · intro h e he
    obtain ⟨hl,hc⟩ := (mem_filter.mp he).2
    rw [map_sub,eval_X,eval_X,sub_ne_zero]
    unfold value
    exact_mod_cast (h _ _ hl.ne hc).symm

lemma box_mem (s : Point) : s ∈ box ↔ ∀ i, s i ≤ powers i := by
  simp only [box,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]

/-- Coordinate 3 has only four possible values. Together with 2 and one
coordinate of each opposite pair it forms a five-clique in the grid. -/
def anchor : Fin 5 → Fin 10 := ![3,2,4,6,8]

def slot : Fin 10 → Fin 5 := ![0,0,1,0,2,2,3,3,4,4]

lemma anchor_slot (i : Fin 5) : slot (anchor i) = i := by fin_cases i <;> rfl

lemma anchor_bound (i : Fin 5) : powers (anchor i) < 5 := by fin_cases i <;> decide

lemma anchor_separation (i : Fin 10) : ∀ j : Fin 5,
    (i.val < 2 ∨ slot i ≠ j) → i ≠ anchor j ∧ cross i (anchor j) := by
  fin_cases i <;> decide

lemma different_slots (i : Fin 10) : ∀ j : Fin 10, 2 ≤ i.val → 2 ≤ j.val →
    i ≠ j → cross i j → slot i ≠ slot j := by
  fin_cases i <;> decide

def pattern (p : Equiv.Perm (Fin 5)) : Point :=
  fun i => if i = 0 then 6 else if i = 1 then 5 else (p (slot i)).val

lemma read_anchor (p : Equiv.Perm (Fin 5)) (i : Fin 5) :
    pattern p (anchor i) = (p i).val := by fin_cases i <;> rfl

lemma pattern_injective : Function.Injective pattern := by
  intro p q h
  apply Equiv.ext
  intro i
  exact Fin.ext (by rw [← read_anchor,← read_anchor,h])

lemma pattern_proper (p : Equiv.Perm (Fin 5)) : Proper (pattern p) := by
  intro i j hne hc
  have hi := (p (slot i)).isLt
  have hj := (p (slot j)).isLt
  have neq : 2 ≤ i.val → 2 ≤ j.val → (p (slot i)).val ≠ (p (slot j)).val :=
    fun h₁ h₂ he => different_slots i j h₁ h₂ hne hc (p.injective (Fin.ext he))
  unfold pattern
  split_ifs <;> omega

lemma pattern_mem (p : Equiv.Perm (Fin 5)) (h : (p 0).val < 4) : pattern p ∈ box := by
  rw [box_mem]
  intro i
  have hp := (p (slot i)).isLt
  fin_cases i <;> simp [pattern,powers,slot] at hp ⊢ <;> omega

lemma perm_of_point {s : Point} (hs : s ∈ box) (hp : Proper s) :
    ∃ p : Equiv.Perm (Fin 5), (p 0).val < 4 ∧ s = pattern p := by
  have b := (box_mem s).mp hs
  let f : Fin 5 → Fin 5 := fun i => ⟨s (anchor i),(b _).trans_lt (anchor_bound i)⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hn
    have h := anchor_separation (anchor i) j (Or.inr (by rw [anchor_slot]; exact hn))
    exact hp _ _ h.1 h.2 (congrArg Fin.val he)
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)
  have val (j : Fin 5) : (p j).val = s (anchor j) := rfl
  have hit (i : Fin 10) (hi : s i < 5) :
      2 ≤ i.val ∧ s i = (p (slot i)).val := by
    obtain ⟨j,hj⟩ := p.surjective ⟨s i,hi⟩
    have eq : s i = (p j).val := (congrArg Fin.val hj).symm
    have hn : ¬(i.val < 2 ∨ slot i ≠ j) := by
      intro ha
      have h := anchor_separation i j ha
      exact hp _ _ h.1 h.2 (eq.trans (val _))
    push Not at hn
    exact ⟨hn.1,by rw [hn.2,eq]⟩
  have low (i : Fin 10) (hi : i.val < 2) : 5 ≤ s i :=
    le_of_not_gt fun hl => hi.not_ge (hit _ hl).1
  have v1 : s 1 = 5 := le_antisymm (b 1) (low 1 (by decide))
  have v0 : s 0 = 6 := by
    have b0 : s 0 ≤ 6 := b 0
    have h0 := low 0 (by decide)
    have hne := hp 0 1 (by decide) (by decide)
    omega
  refine ⟨p,Nat.lt_succ_of_le (show (p 0).val ≤ 3 from b 3),?_⟩
  funext i
  unfold pattern
  split
  · rename_i hi
    exact hi.symm ▸ v0
  split
  · rename_i hi
    exact hi.symm ▸ v1
  · have hsmall (j : Fin 10) : j ≠ 0 → j ≠ 1 → powers j < 5 := by fin_cases j <;> decide
    exact (hit i ((b i).trans_lt (hsmall i (by assumption) (by assumption)))).2

end ErdosNesetrilDelta4.Patch.Grid
