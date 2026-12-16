module

public import ErdosNesetrilDelta4.RAMBlock

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Block

variable {m : Mem} {i j k a b : ℕ}

lemma zero (m : Mem) (i : ℕ) : (unit (.zero i)).Runs m (put m i 0) 1 := by
  intro P pc h
  apply Goes.one
  have he : P[pc]? = some (.zero i) := h.first
  simp only [step,he,put,unit]

lemma inc (m : Mem) (i : ℕ) : (unit (.inc i)).Runs m (put m i (m i+1)) 1 := by
  intro P pc h
  apply Goes.one
  have he : P[pc]? = some (.inc i) := h.first
  simp only [step,he,put,unit]

lemma dec (m : Mem) (i : ℕ) : (unit (.dec i)).Runs m (put m i (m i-1)) 1 := by
  intro P pc h
  apply Goes.one
  have he : P[pc]? = some (.dec i) := h.first
  simp only [step,he,put,unit]

lemma load (m : Mem) (i j : ℕ) : (unit (.load i j)).Runs m (put m i (m (m j))) 1 := by
  intro P pc h
  apply Goes.one
  have he : P[pc]? = some (.load i j) := h.first
  simp only [step,he,put,unit]

lemma store (m : Mem) (i j : ℕ) : (unit (.store i j)).Runs m (put m (m i) (m j)) 1 := by
  intro P pc h
  apply Goes.one
  have he : P[pc]? = some (.store i j) := h.first
  simp only [step,he,put,unit]

def literal (i a : ℕ) : Block :=
  Nat.rec (unit (.zero i)) (fun _ t => t.seq (unit (.inc i))) a

lemma literal_runs (m : Mem) (i a : ℕ) : (literal i a).Runs m (put m i a) (a+1) := by
  induction a with
  | zero => exact zero _ _
  | succ a ih =>
    have h := ih.seq (inc _ i)
    rw [put_eq,put_twice] at h
    exact h

/-- Copy a register via a self-indexed load. This works even if its value
is an address into the reserved work area. -/
def copy (i j : ℕ) : Block := (literal i j).seq (unit (.load i i))

lemma copy_runs (m : Mem) (hne : i ≠ j) :
    (copy i j).Runs m (put m i (m j)) (j+2) := by
  have h := (literal_runs m i j).seq (load _ i i)
  rw [put_eq,put_ne hne.symm,put_twice] at h
  exact h

/-- Loop rule with an arbitrary memory invariant and an explicit variant.
The variant need not be the contents of the tested register. -/
theorem countdown {p : Block} (I : ℕ → Mem → Prop)
    (test : ∀ s t, I s t → (t i = 0 ↔ s = 0))
    (body : ∀ s t, I (s+1) t → ∃ u, p.Runs t u b ∧ I s u)
    (h : I k m) : ∃ u, (loop i p).Runs m u (k*(b+2)+1) ∧ I 0 u := by
  induction k generalizing m with
  | zero =>
    exact ⟨m,(loop_done p ((test 0 m h).mpr rfl)).weaken (by omega),h⟩
  | succ k ih =>
    obtain ⟨t,ht,hi⟩ := body k m h
    obtain ⟨u,hu,hs⟩ := ih hi
    refine ⟨u,(ht.again (fun he => Nat.succ_ne_zero _ ((test _ _ h).mp he)) hu).weaken ?_,hs⟩
    rw [Nat.succ_mul]
    omega

def drain (up : Bool) (i j : ℕ) : Block :=
  loop j ((unit (.dec j)).seq (unit (if up then .inc i else .dec i)))

def shift (up : Bool) (x y : ℕ) := if up then x+y else x-y

lemma commute (m : Mem) (h : i ≠ j) (x y : ℕ) :
    put (put m i x) j y = put (put m j y) i x := by
  funext k
  by_cases hi : k = i
  · subst k; rw [put_ne h,put_eq,put_eq]
  by_cases hj : k = j
  · subst k; rw [put_ne h.symm,put_eq,put_eq]
  rw [put_ne hj,put_ne hi,put_ne hi,put_ne hj]

lemma unchanged (m : Mem) (i : ℕ) : put m i (m i) = m := by
  funext j
  by_cases hj : j = i
  · subst j; exact put_eq _ _ _
  exact put_ne hj _ _

lemma drain_runs (up : Bool) (m : Mem) (hne : i ≠ j) :
    (drain up i j).Runs m (put (put m j 0) i (shift up (m i) (m j))) (4*m j+1) := by
  generalize hx : m j = n
  induction n generalizing m with
  | zero =>
    have he : put (put m j 0) i (shift up (m i) 0) = m := by
      have hu : put m j 0 = m := by rw [← hx]; exact unchanged _ _
      rw [hu]
      have ht : shift up (m i) 0 = m i := by cases up <;> simp [shift]
      rw [ht]
      exact unchanged _ _
    rw [he]
    exact loop_done _ hx
  | succ n ih =>
    let t := put (put m j n) i (shift up (m i) 1)
    have ht : ((unit (.dec j)).seq (unit (if up then .inc i else .dec i))).Runs m t 2 := by
      cases up
      · have h := (dec m j).seq (dec _ i)
        rw [put_ne hne,hx,Nat.add_sub_cancel] at h
        exact h
      · have h := (dec m j).seq (inc _ i)
        rw [put_ne hne,hx,Nat.add_sub_cancel] at h
        exact h
    have hj : t j = n := by unfold t; rw [put_ne hne.symm,put_eq]
    have recStep := ht.again (show m j ≠ 0 by omega) (ih t hj)
    have eq : put (put t j 0) i (shift up (t i) n) =
        put (put m j 0) i (shift up (m i) (n+1)) := by
      unfold t
      rw [put_eq,commute _ hne,put_twice,put_twice]
      congr 1
      cases up <;> simp [shift] <;> omega
    rw [eq] at recStep
    exact recStep.weaken (by omega)

def arithmetic (up : Bool) (i j tmp : ℕ) : Block :=
  (copy tmp j).seq (drain up i tmp)

lemma arithmetic_runs (up : Bool) (m : Mem) (hit : i ≠ k) (hjt : j ≠ k) :
    (arithmetic up i j k).Runs m (put (put m k 0) i (shift up (m i) (m j)))
      (j+2+(4*m j+1)) := by
  have h := (copy_runs m hjt.symm).seq (drain_runs up _ hit)
  rw [put_ne hit,put_eq,put_twice] at h
  exact h

end ErdosNesetrilDelta4.RAM.Block
