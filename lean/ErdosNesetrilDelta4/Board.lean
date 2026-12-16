module

public import ErdosNesetrilDelta4.TreeScan
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree

open Finset

abbrev Row := Fin 4
abbrev Kind := Finset Row
abbrev Column := Kind × ℕ
abbrev Coord := Option (Row ⊕ Column)

def tag (S : Kind) : ℕ :=
  (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 2 else 0) +
  (if 2 ∈ S then 4 else 0) + (if 3 ∈ S then 8 else 0)

lemma tag_inj : Function.Injective tag := by
  unfold Function.Injective
  decide +kernel

def code : Coord → ℕ
  | none => 0
  | some (.inl i) => 1 + i.val
  | some (.inr c) => 5 + Nat.pair (tag c.1) c.2

lemma code_inj : Function.Injective code := by
  rintro (_|(i|⟨S,k⟩)) (_|(j|⟨T,l⟩)) he
  · rfl
  all_goals simp only [code] at he
  all_goals try solve | exfalso; omega
  · exact congrArg (fun i : Row => some (Sum.inl i)) (Fin.ext (by omega))
  · have h := congrArg Nat.unpair (Nat.add_left_cancel he)
    rw [Nat.unpair_pair,Nat.unpair_pair] at h
    obtain ⟨ht,rfl⟩ := Prod.mk.inj h
    rw [tag_inj ht]

def row (i : Row) := code (some (.inl i))
def col (c : Column) := code (some (.inr c))
def rows : List Row := [0,1,2,3]
def pairs : List Kind := [{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]

lemma in_rows (i : Row) : i ∈ rows := by fin_cases i <;> decide

lemma in_pairs (S : Kind) : S ∈ pairs ↔ S.card = 2 := by
  constructor
  · intro h
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  intro h
  obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp h
  fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | decide

/-- Row indices start at zero. The last two rows may themselves be
adjacent only when both of their spokes are unmarked. -/
structure Board where
  r : ℕ
  chord : Bool
  doubles : Finset Kind

namespace Board

variable (b : Board)

def spoke (i : Row) := i.val < b.r
instance (i : Row) : Decidable (b.spoke i) := inferInstanceAs (Decidable (i.val < b.r))

def chordAt (i : Row) : ℕ := if b.chord && decide (2 ≤ i.val) then 1 else 0
def uses (i : Row) := (b.doubles.filter (i ∈ ·)).card
def left (i : Row) := 3 - b.chordAt i - b.uses i

def slots : List Column :=
  (((pairs.filter fun S => decide (S ∈ b.doubles)).map fun S => (S,0)) ++
  (rows.flatMap fun i => (List.range (b.left i)).map fun k => (({i} : Kind),k))) ++
  [(∅,0),(∅,1)]

lemma slot (S : Kind) (k : ℕ) :
    (S,k) ∈ b.slots ↔
      (S.card = 2 ∧ S ∈ b.doubles ∧ k = 0) ∨
      (∃ i, S = {i} ∧ k < b.left i) ∨ (S = ∅ ∧ k < 2) := by
  simp only [slots,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,
    List.mem_flatMap,List.mem_range,in_rows,true_and,in_pairs,Prod.mk.injEq,List.mem_cons,
    List.not_mem_nil,or_false]
  constructor
  · rintro ((⟨T,⟨ht,hd⟩,rfl,rfl⟩|⟨i,j,hj,rfl,rfl⟩)|h|h)
    · exact .inl ⟨ht,hd,rfl⟩
    · exact .inr (.inl ⟨i,rfl,hj⟩)
    · exact .inr (.inr ⟨h.1,by omega⟩)
    exact .inr (.inr ⟨h.1,by omega⟩)
  rintro (⟨hs,hd,rfl⟩|⟨i,rfl,hk⟩|⟨rfl,hk⟩)
  · exact .inl (.inl ⟨_,⟨hs,hd⟩,rfl,rfl⟩)
  · exact .inl (.inr ⟨i,k,hk,rfl,rfl⟩)
  exact .inr (by rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp)

def spokes : List Edge := (rows.filter fun i => decide (b.spoke i)).map fun i => (0,row i)

def near : List Edge :=
  b.slots.flatMap fun c => (rows.filter fun i => decide (i ∈ c.1)).map fun i => (row i,col c)

def base : List Edge :=
  ((rows.map fun i => (0,row i)) ++
    (if b.chord then [(row 2,row 3)] else [])) ++ b.near

def possible (c d : Column) : Prop :=
  col c < col d ∧ (∀ i, b.spoke i → i ∈ c.1 ∨ i ∈ d.1) ∧
    ∀ i ∈ c.1, i ∉ d.1

instance (c d : Column) : Decidable (b.possible c d) := by
  unfold possible
  infer_instance

def far : List Edge := b.slots.flatMap fun c =>
  (b.slots.filter fun d => decide (b.possible c d)).map fun d => (col c,col d)

def check : Bool :=
  if rows.any (fun i => decide (3 < b.chordAt i + b.uses i)) then true else
    scan b.r (b.near ++ b.far) (build b.base) b.spokes

lemma mem_spokes (e : Edge) : e ∈ b.spokes ↔ ∃ i, b.spoke i ∧ (0,row i) = e := by
  simp only [spokes,List.mem_map,List.mem_filter,in_rows,true_and,decide_eq_true_eq]

lemma mem_near (e : Edge) :
    e ∈ b.near ↔ ∃ c ∈ b.slots, ∃ i ∈ c.1, (row i,col c) = e := by
  simp only [near,List.mem_flatMap,List.mem_map,List.mem_filter,in_rows,true_and,decide_eq_true_eq]

lemma mem_far (e : Edge) :
    e ∈ b.far ↔ ∃ c ∈ b.slots, ∃ d ∈ b.slots, b.possible c d ∧ (col c,col d) = e := by
  simp only [far,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,and_assoc]

end Board
end ErdosNesetrilDelta4.Appendix.Tree
