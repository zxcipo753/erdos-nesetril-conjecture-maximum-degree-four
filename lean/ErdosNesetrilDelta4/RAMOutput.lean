module

public import ErdosNesetrilDelta4.RAMInput
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Block

open Cost

def bumpFour (i : ℕ) : Block :=
  (((unit (.inc i)).seq (unit (.inc i))).seq (unit (.inc i))).seq (unit (.inc i))

def downFour (i : ℕ) : Block :=
  (((unit (.dec i)).seq (unit (.dec i))).seq (unit (.dec i))).seq (unit (.dec i))

lemma bumpFour_ok (m : Mem) (i : ℕ) : (bumpFour i).Runs m (put m i (m i+4)) 4 := by
  have r := (((inc m i).seq (inc _ i)).seq (inc _ i)).seq (inc _ i)
  simpa only [bumpFour,put_eq,put_twice,Nat.add_assoc,Nat.reduceAdd] using r

lemma downFour_ok (m : Mem) (i : ℕ) : (downFour i).Runs m (put m i (m i-4)) 4 := by
  have r := (((dec m i).seq (dec _ i)).seq (dec _ i)).seq (dec _ i)
  simpa only [downFour,put_eq,put_twice,Nat.sub_sub,Nat.reduceAdd] using r

def prepare : Block :=
  (((((copy 4 3).seq (arithmetic true 4 0 5)).seq (copy 2 4)).seq (bumpFour 2)).seq
    (literal 1 5)).seq (downFour 0)

structure Filling (base N : ℕ) (v : Vector) (s : ℕ) (m : Mem) : Prop where
  separate : N+5 < base
  low : 5 ≤ m 1
  left : m 0 = s
  last : m 1 + s = N+1
  src : m 2 + 1 = base + m 1
  start : m 4 = base
  table : Written m base N v
  out : ∀ j, 4 ≤ j → j+1 < m 1 → m (j+1) = v j

lemma prepare_ok {m : Mem} {l N : ℕ} {v : Vector} (hl : 6 ≤ l) (hn : 4 ≤ N)
    (e : m 0 = N) (g : m 3 = l+1) (w : Written m (l+1+N) N v) :
    ∃ t, prepare.Runs m t (5+(2+(4*N+1))+6+4+6+4) ∧ Filling (l+1+N) N v (N-4) t := by
  have a := (((((copy_runs m (show 4 ≠ 3 by decide)).seq
    (arithmetic_runs true _ (show 4 ≠ 5 by decide) (show 0 ≠ 5 by decide))).seq
    (copy_runs _ (show 2 ≠ 4 by decide))).seq (bumpFour_ok _ 2)).seq
    (literal_runs _ 1 5)).seq (downFour_ok _ 0)
  simp [put,shift,e,g] at a
  refine ⟨_,a,⟨by omega,by simp,by simp,?_,?_,by simp,?_,?_⟩⟩
  · simp; omega
  · simp
  · intro j hj
    have large : 5 < l+1+N+j := by omega
    generalize hx : l+1+N+j = x at large ⊢
    have hw := w j hj
    rw [hx] at hw
    simp only [Function.update_of_ne (by omega : x ≠ 0),Function.update_of_ne (by omega : x ≠ 1),
      Function.update_of_ne (by omega : x ≠ 2),Function.update_of_ne (by omega : x ≠ 4),
      Function.update_of_ne (by omega : x ≠ 5),hw]
  intro j hj ht
  simp at ht
  omega

def blit : Block :=
  ((((unit (.load 3 2)).seq (unit (.store 1 3))).seq (unit (.inc 1))).seq
    (unit (.inc 2))).seq (unit (.dec 0))

variable {base N s : ℕ} {v : Vector} {m : Mem}

lemma Filling.step (h : Filling base N v (s+1) m) :
    ∃ t, blit.Runs m t 5 ∧ Filling base N v s t := by
  have h1 := h.low
  have high := h.last
  have src := h.src
  have sep := h.separate
  have eq : m (m 2) = v (m 1-1) := by
    rw [show m 2 = base + (m 1-1) by omega]
    exact h.table _ (by omega)
  have a := ((((load m 3 2).seq (store _ 1 3)).seq (inc _ 1)).seq (inc _ 2)).seq (dec _ 0)
  simp only [put_eq,put_ne (by decide : 1 ≠ 3),put_ne (by decide : 2 ≠ 1),
    put_ne (by decide : 2 ≠ 3),put_ne (by decide : 0 ≠ 2),put_ne (by decide : 0 ≠ 1),
    put_ne (by decide : 0 ≠ 3),put_ne (by omega : 0 ≠ m 1),put_ne (by omega : 1 ≠ m 1),
    put_ne (by omega : 2 ≠ m 1),h.left,eq,Nat.add_sub_cancel] at a
  refine ⟨_,a,⟨sep,?_,put_eq _ _ _,?_,?_,?_,?_,?_⟩⟩
  · simp [put]; omega
  · simp [put]; omega
  · simp [put]; omega
  · simp [put,show 4 ≠ m 1 by omega,h.start]
  · intro j hj
    rw [put_ne (by omega : base+j ≠ 0),put_ne (by omega : base+j ≠ 2),
      put_ne (by omega : base+j ≠ 1),put_ne (by omega : base+j ≠ m 1),
      put_ne (by omega : base+j ≠ 3)]
    exact h.table j hj
  intro j hj hk
  simp [put] at hk
  rw [put_ne (by omega : j+1 ≠ 0),put_ne (by omega : j+1 ≠ 2),put_ne (by omega : j+1 ≠ 1)]
  by_cases he : j+1 = m 1
  · rw [he,put_eq,← he,Nat.add_sub_cancel]
  rw [put_ne he,put_ne (by omega : j+1 ≠ 3)]
  exact h.out j hj (by omega)

def closeRow : Block :=
  (((((((copy 0 4).seq (unit (.load 1 0))).seq (unit (.inc 0))).seq (unit (.load 2 0))).seq
    (unit (.inc 0))).seq (unit (.load 3 0))).seq (unit (.inc 0))).seq (unit (.load 4 0))

lemma Filling.finish (h : Filling base N v 0 m) :
    ∃ t, closeRow.Runs m t 13 ∧ Written t 1 N v := by
  have high := h.last
  have low := h.low
  have sep := h.separate
  have a := (((((((copy_runs m (show 0 ≠ 4 by decide)).seq (load _ 1 0)).seq (inc _ 0)).seq
    (load _ 2 0)).seq (inc _ 0)).seq (load _ 3 0)).seq (inc _ 0)).seq (load _ 4 0)
  have ht (i : ℕ) (hi : i < 4) := h.table i (by omega)
  have hz : m base = v 0 := ht 0 (by decide)
  simp only [Nat.add_assoc,h.start,put_eq,put_ne (by decide : 0 ≠ 1),put_ne (by decide : 0 ≠ 2),
    put_ne (by decide : 0 ≠ 3),put_ne (by omega : base ≠ 0),
    put_ne (by omega : base+1 ≠ 0),put_ne (by omega : base+1 ≠ 1),
    put_ne (by omega : base+2 ≠ 0),put_ne (by omega : base+2 ≠ 1),
    put_ne (by omega : base+2 ≠ 2),put_ne (by omega : base+3 ≠ 0),
    put_ne (by omega : base+3 ≠ 1),put_ne (by omega : base+3 ≠ 2),
    put_ne (by omega : base+3 ≠ 3),hz,ht 1 (by decide),ht 2 (by decide),ht 3 (by decide)] at a
  refine ⟨_,a,?_⟩
  intro j hj
  rw [Nat.add_comm 1 j]
  by_cases k : 4 ≤ j
  · simp only [put_ne (by omega : j+1 ≠ 0),put_ne (by omega : j+1 ≠ 1),
      put_ne (by omega : j+1 ≠ 2),put_ne (by omega : j+1 ≠ 3),put_ne (by omega : j+1 ≠ 4)]
    exact h.out _ k (by omega)
  interval_cases j <;> simp [put]

def output := (prepare.seq (loop 0 blit)).seq closeRow

theorem output_ok {l : ℕ} (hl : 6 ≤ l) (hn : 4 ≤ N)
    (e : m 0 = N) (g : m 3 = l+1) (w : Written m (l+1+N) N v) :
    ∃ t, output.Runs m t (11*N+50) ∧ Written t 1 N v := by
  obtain ⟨t,a,f⟩ := prepare_ok hl hn e g w
  obtain ⟨u,c,k⟩ := countdown (i := 0) (Filling (l+1+N) N v)
    (fun _ _ h => by rw [h.left]) (fun _ _ h => h.step) f
  obtain ⟨q,d,r⟩ := k.finish
  exact ⟨q,((a.seq c).seq d).weaken (by omega),r⟩

end ErdosNesetrilDelta4.RAM.Block
