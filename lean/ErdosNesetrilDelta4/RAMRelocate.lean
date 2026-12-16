module

public import ErdosNesetrilDelta4.RAMPadding

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Block

open Cost

def downFive (i : ℕ) : Block :=
  ((((unit (.dec i)).seq (unit (.dec i))).seq (unit (.dec i))).seq
    (unit (.dec i))).seq (unit (.dec i))

lemma downFive_ok (m : Mem) (i : ℕ) :
    (downFive i).Runs m (put m i (m i-5)) 5 := by
  have r := ((((dec m i).seq (dec _ i)).seq (dec _ i)).seq (dec _ i)).seq (dec _ i)
  simpa only [downFive,put_eq,put_twice,Nat.sub_sub,Nat.reduceAdd] using r

def setup (l : ℕ) : Block :=
  ((((copy 1 2).seq (downFive 1)).seq (copy 3 2)).seq (literal 4 l)).seq
    (arithmetic true 4 2 5)

/-- At countdown s the source address is s+5. All entries strictly above
that address have been relocated, and all remaining inputs are intact. -/
structure Moving (l : ℕ) (m : Mem) (s : ℕ) (t : Mem) : Prop where
  size : t 0 = m 0
  padded : t 2 = pad (m 0)
  left : t 1 = s
  src : t 3 = s+5
  dst : t 4 = l+(s+5)
  saved : ∀ i, 5 < i → i ≤ s+5 → t i = m i
  done : ∀ i, s+5 < i → i ≤ pad (m 0) → t (l+i) = m i

lemma setup_ok (m : Mem) (l : ℕ) :
    ∃ t, (allocate.seq (setup l)).Runs m t
      (allocTime (m 0)+(4+5+4+(l+1)+(4+(4*pad (m 0)+1)))) ∧
      Moving l m (pad (m 0)-5) t := by
  obtain ⟨u,hu,eu,ku⟩ := allocate_ok m
  have a := ((((copy_runs u (show 1 ≠ 2 by decide)).seq (downFive_ok _ 1)).seq
    (copy_runs _ (show 3 ≠ 2 by decide))).seq (literal_runs _ 4 l)).seq
      (arithmetic_runs true _ (show 4 ≠ 5 by decide) (show 2 ≠ 5 by decide))
  simp only [put_eq,put_ne (by decide : 2 ≠ 1),put_ne (by decide : 2 ≠ 3),
    put_ne (by decide : 2 ≠ 4),eu,put_twice,shift,↓reduceIte] at a
  refine ⟨_,hu.seq a,?_⟩
  have floor := pad_floor (m 0)
  constructor
  · simp [put,ku 0 (.inl rfl)]
  · simp [put,eu]
  · simp [put]
  · simp [put]; omega
  · simp [put]; omega
  · intro i hi _
    simp only [put,Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 4),Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 1)]
    exact ku i (.inr hi)
  intro i _ _
  omega

def slide : Block :=
  ((((unit (.load 5 3)).seq (unit (.store 4 5))).seq (unit (.dec 1))).seq
    (unit (.dec 3))).seq (unit (.dec 4))

lemma Moving.step {l s : ℕ} {m t : Mem} (h : Moving l m (s+1) t) :
    ∃ u, slide.Runs t u 5 ∧ Moving l m s u := by
  have a := ((((load t 5 3).seq (store _ 4 5)).seq (dec _ 1)).seq (dec _ 3)).seq (dec _ 4)
  let j := s+1+5
  have hj : 5 < j := by unfold j; omega
  have hs : t 3 = j := h.src
  have hd : t 4 = l+j := h.dst
  simp only [hs,hd,h.saved j hj le_rfl,put_eq,put_ne (by decide : 4 ≠ 5),
    put_ne (by decide : 1 ≠ 5),put_ne (by decide : 3 ≠ 5),put_ne (by decide : 3 ≠ 1),
    put_ne (by decide : 4 ≠ 1),put_ne (by decide : 4 ≠ 3),put_ne (by omega : 1 ≠ l+j),
    put_ne (by omega : 3 ≠ l+j),put_ne (by omega : 4 ≠ l+j),h.left,Nat.add_sub_cancel] at a
  refine ⟨_,a,?_⟩
  constructor
  · simp [put,show 0 ≠ l+j by omega,h.size]
  · simp [put,show 2 ≠ l+j by omega,h.padded]
  · simp [put]
  · simp [put]; unfold j; omega
  · simp [put]; unfold j; omega
  · intro i hi hu
    have lt : i < j := by unfold j; omega
    simp only [put,Function.update_of_ne (by omega : i ≠ 4),
      Function.update_of_ne (by omega : i ≠ 3),Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ l+j),Function.update_of_ne (by omega : i ≠ 5)]
    exact h.saved _ hi lt.le
  intro i hi hu
  simp only [put_ne (by omega : l+i ≠ 4),put_ne (by omega : l+i ≠ 3),put_ne (by omega : l+i ≠ 1)]
  by_cases e : i = j
  · subst i
    exact put_eq _ _ _
  rw [put_ne (by omega : l+i ≠ l+j),put_ne (by omega : l+i ≠ 5)]
  exact h.done i (by unfold j at e; omega) hu

def relocate (l : ℕ) := (allocate.seq (setup l)).seq (loop 1 slide)

def moveTime (l : ℕ) :=
  allocTime + (num (4+5+4+(l+1)+5)+num 4*padded)+(padded*num 7+num 1)

lemma relocate_ok (l : ℕ) (m : Mem) :
    ∃ t, (relocate l).Runs m t (moveTime l (m 0)) ∧ Moving l m 0 t := by
  obtain ⟨u,hu,ku⟩ := setup_ok m l
  obtain ⟨t,ht,kt⟩ := countdown (i := 1) (Moving l m)
    (fun _ _ g => by rw [g.left]) (fun _ _ g => g.step) ku
  refine ⟨t,(hu.seq ht).weaken ?_,kt⟩
  simp only [moveTime,add_eval,mul_eval,num_eval,padded_eval]
  omega

end ErdosNesetrilDelta4.RAM.Block
