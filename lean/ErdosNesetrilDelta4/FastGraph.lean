module

public import ErdosNesetrilDelta4.TreeTable

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Fast

open Finset ErdosNesetrilDelta4.Appendix.Tree

/-- Adjacency row storing at most four dense vertex indices without `Finset` or `Quot`. -/
inductive Row4 where
  | r0
  | r1 (a : ℕ)
  | r2 (a b : ℕ)
  | r3 (a b c : ℕ)
  | r4 (a b c d : ℕ)
  deriving DecidableEq

namespace Row4

def len : Row4 → ℕ
  | r0 => 0
  | r1 _ => 1
  | r2 _ _ => 2
  | r3 _ _ _ => 3
  | r4 _ _ _ _ => 4

def mem (x : ℕ) : Row4 → Bool
  | r0 => false
  | r1 a => x == a
  | r2 a b => x == a || x == b
  | r3 a b c => x == a || x == b || x == c
  | r4 a b c d => x == a || x == b || x == c || x == d

def add (x : ℕ) (r : Row4) : Row4 :=
  if r.mem x then r else
  match r with
  | r0 => r1 x
  | r1 a => r2 x a
  | r2 a b => r3 x a b
  | r3 a b c => r4 x a b c
  | r4 a b c d => r4 a b c d

def disjoint (r s : Row4) : Bool :=
  match r with
  | r0 => true
  | r1 a => !(s.mem a)
  | r2 a b => !(s.mem a) && !(s.mem b)
  | r3 a b c => !(s.mem a) && !(s.mem b) && !(s.mem c)
  | r4 a b c d => !(s.mem a) && !(s.mem b) && !(s.mem c) && !(s.mem d)

def all (p : ℕ → Bool) : Row4 → Bool
  | r0 => true
  | r1 a => p a
  | r2 a b => p a && p b
  | r3 a b c => p a && p b && p c
  | r4 a b c d => p a && p b && p c && p d

def count (p : ℕ → Bool) : Row4 → ℕ
  | r0 => 0
  | r1 a => if p a then 1 else 0
  | r2 a b => (if p a then 1 else 0) + (if p b then 1 else 0)
  | r3 a b c => (if p a then 1 else 0) + (if p b then 1 else 0) + (if p c then 1 else 0)
  | r4 a b c d =>
    (if p a then 1 else 0) + (if p b then 1 else 0) +
      (if p c then 1 else 0) + (if p d then 1 else 0)

def toList : Row4 → List ℕ
  | r0 => []
  | r1 a => [a]
  | r2 a b => [a, b]
  | r3 a b c => [a, b, c]
  | r4 a b c d => [a, b, c, d]

def toFinset (r : Row4) : Finset ℕ := r.toList.toFinset

lemma len_eq_length (r : Row4) : r.len = r.toList.length := by
  cases r <;> rfl

lemma mem_iff_toList (r : Row4) (x : ℕ) : r.mem x = true ↔ x ∈ r.toList := by
  cases r <;> simp [mem, toList, or_assoc]

lemma mem_iff_toFinset (r : Row4) (x : ℕ) : r.mem x = true ↔ x ∈ r.toFinset := by
  rw [toFinset, List.mem_toFinset, mem_iff_toList]

lemma card_toFinset_eq_len {r : Row4} (h : r.toList.Nodup) : r.toFinset.card = r.len := by
  rw [toFinset, List.toFinset_card_of_nodup h, len_eq_length]

lemma add_nodup {r : Row4} {x : ℕ} (hn : r.toList.Nodup)
    (hl : r.len < 4 ∨ r.mem x = true) : (r.add x).toList.Nodup := by
  unfold add
  by_cases hm : r.mem x = true
  · rw [ite_eq_left hm]; exact hn
  · rw [ite_eq_right hm]
    have hnot : x ∉ r.toList := fun hx => hm ((mem_iff_toList r x).mpr hx)
    cases r with
    | r0 => exact List.nodup_singleton x
    | r1 a => exact List.nodup_cons.mpr ⟨hnot, hn⟩
    | r2 a b => exact List.nodup_cons.mpr ⟨hnot, hn⟩
    | r3 a b c => exact List.nodup_cons.mpr ⟨hnot, hn⟩
    | r4 a b c d =>
      rcases hl with hlt | hmem
      · simp [len] at hlt
      · exact (hm hmem).elim

lemma mem_add {r : Row4} {x : ℕ} (hl : r.len < 4 ∨ r.mem x = true) (y : ℕ) :
    (r.add x).mem y = true ↔ y = x ∨ r.mem y = true := by
  unfold add
  by_cases hm : r.mem x = true
  · rw [ite_eq_left hm]
    constructor
    · exact Or.inr
    · rintro (rfl | hy)
      · exact hm
      · exact hy
  · rw [ite_eq_right hm]
    cases r with
    | r0 => simp [mem]
    | r1 a => simp [mem]
    | r2 a b => simp [mem, or_assoc]
    | r3 a b c => simp [mem, or_assoc]
    | r4 a b c d =>
      rcases hl with hlt | hmem
      · simp [len] at hlt
      · exact (hm hmem).elim

lemma disjoint_iff (r s : Row4) :
    r.disjoint s = true ↔ ∀ x, r.mem x = true → s.mem x = false := by
  simp_rw [mem_iff_toList r]
  cases r <;> simp [disjoint, toList, or_imp, forall_and, and_assoc]

lemma all_iff (r : Row4) (p : ℕ → Bool) :
    r.all p = true ↔ ∀ x, r.mem x = true → p x = true := by
  simp_rw [mem_iff_toList r]
  cases r <;> simp [all, toList, or_imp, forall_and, and_assoc]

lemma count_eq_filter (r : Row4) (p : ℕ → Bool) :
    r.count p = (r.toList.filter p).length := by
  cases r with
  | r0 => rfl
  | r1 a => cases ha : p a <;> simp [count, toList, ha]
  | r2 a b => cases ha : p a <;> cases hb : p b <;> simp [count, toList, ha, hb]
  | r3 a b c =>
    cases ha : p a <;> cases hb : p b <;> cases hc : p c <;>
      simp [count, toList, ha, hb, hc]
  | r4 a b c d =>
    cases ha : p a <;> cases hb : p b <;> cases hc : p c <;> cases hd : p d <;>
      simp [count, toList, ha, hb, hc, hd]

lemma count_eq_card {r : Row4} (hn : r.toList.Nodup) (p : ℕ → Bool) :
    r.count p = (r.toFinset.filter fun x => p x = true).card := by
  rw [count_eq_filter, ← List.toFinset_card_of_nodup (hn.filter p)]
  congr 1
  ext x
  simp [toFinset]

lemma inter_card_eq_count {r : Row4} (hn : r.toList.Nodup) (s : Row4) :
    (r.toFinset ∩ s.toFinset).card = r.count (fun z => s.mem z) := by
  rw [count_eq_card hn]
  congr 1
  ext z
  simp [mem_inter, mem_filter, mem_iff_toFinset]

end Row4

/-- Four-slot block for O(1) kernel indexing without list traversal. -/
structure Quad (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α

namespace Quad

variable {α : Type}

def const (v : α) : Quad α := ⟨v, v, v, v⟩

def get (q : Quad α) : ℕ → α
  | 0 => q.x0
  | 1 => q.x1
  | 2 => q.x2
  | _ => q.x3

def set (q : Quad α) (i : ℕ) (v : α) : Quad α :=
  match i with
  | 0 => { q with x0 := v }
  | 1 => { q with x1 := v }
  | 2 => { q with x2 := v }
  | _ => { q with x3 := v }

lemma get_const (v : α) (i : ℕ) : (const v).get i = v := by
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

lemma get_set_eq (q : Quad α) {i : ℕ} (hi : i < 4) (v : α) : (q.set i v).get i = v := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

lemma get_set_ne (q : Quad α) {i j : ℕ} (hi : i < 4) (hj : j < 4) (hne : i ≠ j) (v : α) :
    (q.set i v).get j = q.get j := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | rfl

end Quad

/-- Twenty-slot O(1) vector built from five four-slot blocks. -/
structure Vec20 (α : Type) where
  q0 : Quad α
  q1 : Quad α
  q2 : Quad α
  q3 : Quad α
  q4 : Quad α

namespace Vec20

variable {α : Type}

def const (v : α) : Vec20 α :=
  ⟨Quad.const v, Quad.const v, Quad.const v, Quad.const v, Quad.const v⟩

def get (g : Vec20 α) (i : ℕ) : α :=
  match i / 4 with
  | 0 => g.q0.get (i % 4)
  | 1 => g.q1.get (i % 4)
  | 2 => g.q2.get (i % 4)
  | 3 => g.q3.get (i % 4)
  | _ => g.q4.get (i % 4)

def set (g : Vec20 α) (i : ℕ) (v : α) : Vec20 α :=
  match i / 4 with
  | 0 => { g with q0 := g.q0.set (i % 4) v }
  | 1 => { g with q1 := g.q1.set (i % 4) v }
  | 2 => { g with q2 := g.q2.set (i % 4) v }
  | 3 => { g with q3 := g.q3.set (i % 4) v }
  | _ => { g with q4 := g.q4.set (i % 4) v }

lemma get_const (v : α) (i : ℕ) : (const v).get i = v := by
  unfold get const
  split <;> exact Quad.get_const v _

lemma get_set_eq (g : Vec20 α) {i : ℕ} (hi : i < 20) (v : α) : (g.set i v).get i = v := by
  have hm : i % 4 < 4 := Nat.mod_lt i (by omega)
  have hd : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨ i / 4 = 4 := by omega
  rcases hd with h | h | h | h | h <;> simp [get, set, h, Quad.get_set_eq _ hm]

lemma get_set_ne (g : Vec20 α) {i j : ℕ} (hi : i < 20) (hj : j < 20) (hne : i ≠ j) (v : α) :
    (g.set i v).get j = g.get j := by
  have hmi : i % 4 < 4 := Nat.mod_lt i (by omega)
  have hmj : j % 4 < 4 := Nat.mod_lt j (by omega)
  have hdi : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨ i / 4 = 4 := by omega
  have hdj : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 ∨ j / 4 = 4 := by omega
  by_cases hq : i / 4 = j / 4
  · have hrm : i % 4 ≠ j % 4 := by omega
    rcases hdi with h | h | h | h | h
    · simp [get, set, h, ← hq, Quad.get_set_ne _ hmi hmj hrm]
    · simp [get, set, h, ← hq, Quad.get_set_ne _ hmi hmj hrm]
    · simp [get, set, h, ← hq, Quad.get_set_ne _ hmi hmj hrm]
    · simp [get, set, h, ← hq, Quad.get_set_ne _ hmi hmj hrm]
    · simp [get, set, h, ← hq, Quad.get_set_ne _ hmi hmj hrm]
  · rcases hdi with h | h | h | h | h <;> rcases hdj with k | k | k | k | k <;>
      first | exact (hq (h.trans k.symm)).elim | simp [get, set, h, k]

end Vec20

abbrev Graph := Vec20 Row4

def Graph.empty : Graph := Vec20.const Row4.r0

def Graph.link (G : Graph) (a b : ℕ) : Graph :=
  let G1 := G.set a ((G.get a).add b)
  G1.set b ((G1.get b).add a)

def Graph.build (L : List Edge) : Graph :=
  L.foldl (fun G e => G.link e.1 e.2) Graph.empty

def fOpenSide (A R : Graph) (x y : ℕ) : Bool :=
  let ax := A.get x
  let ay := A.get y
  let ry := R.get y
  Nat.blt ax.len 4 &&
    ax.all (fun i => !(ry.mem i) && Nat.blt ((A.get i).count (fun z => ay.mem z)) 2)

def fCanLink (A R : Graph) (x y : ℕ) : Bool :=
  (A.get x).mem y || (fOpenSide A R x y && fOpenSide A R y x)

def fMet (A : Graph) (p q : Edge) : Bool :=
  p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2 ||
    (A.get p.1).mem q.1 || (A.get p.1).mem q.2 ||
    (A.get p.2).mem q.1 || (A.get p.2).mem q.2

def fHits (A : Graph) (x y : ℕ) : ℕ :=
  let ax := A.get x
  (A.get y).count (fun z => !(z == x) && Nat.ble 2 ((A.get z).count (fun w => ax.mem w)))

def fPrice (A : Graph) (p : Edge) : ℕ :=
  2520 / (6 + fHits A p.1 p.2)

def Graph.Nodup (G : Graph) (n : ℕ) : Prop :=
  ∀ i, i < n → (G.get i).toList.Nodup

def Graph.Mirror (G : Graph) (n : ℕ) : Prop :=
  ∀ i j, i < n → j < n → (G.get i).mem j = true → (G.get j).mem i = true

def Graph.Bounded (G : Graph) (n : ℕ) : Prop :=
  ∀ i j, i < n → (G.get i).mem j = true → j < n

end ErdosNesetrilDelta4.Appendix.Fast
