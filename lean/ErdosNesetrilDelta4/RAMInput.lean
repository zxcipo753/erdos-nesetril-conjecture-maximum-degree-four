module

public import ErdosNesetrilDelta4.RAMRelocate

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Block

open Cost

def Bits (m : Mem) := ∀ i, 0 < i → m i ≤ 1

structure Copied (l : ℕ) (m : Mem) (j : ℕ) (t : Mem) : Prop where
  size : t 0 = m 0
  padded : t 2 = pad (m 0)
  dst : t 4 = l+j
  done : ∀ i, j < i → i ≤ pad (m 0) → t (l+i) = m i

def replaceBit (b : ℕ) := ((literal 5 b).seq (unit (.store 4 5))).seq (unit (.dec 4))

lemma Copied.more {l j : ℕ} {m t : Mem} (hl : 6 ≤ l) (h : Copied l m (j+1) t) (hm : Bits m) :
    ∃ u, (replaceBit (m (j+1))).Runs t u 4 ∧ Copied l m j u := by
  have a := ((literal_runs t 5 (m (j+1))).seq (store _ 4 5)).seq (dec _ 4)
  rw [put_ne (by decide : 4 ≠ 5),put_eq,h.dst,
    put_ne (by omega : 4 ≠ l+(j+1)),put_ne (by decide : 4 ≠ 5),h.dst] at a
  refine ⟨_,a.weaken (by have := hm (j+1) (by omega); omega),?_⟩
  constructor
  · simp [put,show 0 ≠ l+(j+1) by omega,h.size]
  · simp [put,show 2 ≠ l+(j+1) by omega,h.padded]
  · rw [put_eq]; omega
  intro i hi hu
  rw [put_ne (by omega : l+i ≠ 4)]
  by_cases he : i = j+1
  · subst i
    exact put_eq _ _ _
  rw [put_ne (by omega : l+i ≠ l+(j+1)),put_ne (by omega : l+i ≠ 5)]
  exact h.done i (by omega) hu

/-- Only five input bits are overwritten by the relocation code. Branch on
them before entering that block, then restore them in descending order. -/
lemma protect (l : ℕ) (hl : 6 ≤ l) (k : ℕ) (hk : k ≤ 5) :
    ∃ p : Block, ∀ m, Bits m →
      ∃ t, p.Runs m t (moveTime l (m 0) + 6*k) ∧ Copied l m (5-k) t := by
  induction k with
  | zero =>
    refine ⟨relocate l,fun m _ => ?_⟩
    obtain ⟨t,ht,u⟩ := relocate_ok l m
    exact ⟨t, by simpa only [Nat.mul_zero, Nat.add_zero] using ht, u.size, u.padded, u.dst, u.done⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    let j := 5-(k+1)
    refine ⟨cond (j+1) (p.seq (replaceBit 0)) (p.seq (replaceBit 1)),fun m hm => ?_⟩
    obtain ⟨t,ht,u⟩ := hp m hm
    rw [show 5-k = j+1 by unfold j; omega] at u
    obtain ⟨v,hv,g⟩ := u.more hl hm
    refine ⟨v,?_,g⟩
    by_cases e : m (j+1) = 0
    · rw [e] at hv
      exact ((ht.seq hv).onZero _ e).weaken (by omega)
    have a : m (j+1) = 1 := by have := hm (j+1) (by omega); omega
    rw [a] at hv
    exact ((ht.seq hv).onPos _ e).weaken (by omega)

def enter : Block :=
  (((((copy 3 4).seq (unit (.inc 3))).seq (copy 1 3)).seq
    (arithmetic true 1 2 5)).seq (copy 4 0)).seq (copy 0 2)

lemma Copied.enter {l : ℕ} {m t : Mem} (hl : 6 ≤ l) (h : Copied l m 0 t) (hm : Bits m)
    (S : Finset Key) :
    ∃ u, Block.enter.Runs t u (6+1+5+(4+(4*pad (m 0)+1))+2+4) ∧
      Matches S l (encoded m) u layout ∧ u 3 = l+1 ∧ u 1 = l+1+pad (m 0) := by
  have a := (((((copy_runs t (show 3 ≠ 4 by decide)).seq (inc _ 3)).seq
    (copy_runs _ (show 1 ≠ 3 by decide))).seq (arithmetic_runs true _
      (show 1 ≠ 5 by decide) (show 2 ≠ 5 by decide))).seq
    (copy_runs _ (show 4 ≠ 0 by decide))).seq (copy_runs _ (show 0 ≠ 2 by decide))
  simp [put,shift,h.dst,h.size,h.padded] at a
  refine ⟨_,a,⟨?_,?_,?_⟩,?_,?_⟩
  · simp [encoded]
  · simp; omega
  · intro x _
    have hp := pad_floor (m 0)
    cases ex : x.2 with
    | false =>
      have he : m 0 ≤ pad (m 0) := (Nat.le_succ _).trans (pad_large _)
      simp [Stores,encoded,Input.get,layout,ex,min_eq_right he]
    | true =>
      simp only [Stores,encoded,Input.get,layout,ex,↓reduceIte]
      refine ⟨by simp,by simp,?_⟩
      intro j hj
      have he := hm (j+1) (by omega)
      have hu := h.done (j+1) (by omega) hj
      rw [show l+(j+1) = l+1+j by omega] at hu
      simp [show l+1+j ≠ 1 by omega, show l+1+j ≠ 3 by omega,
        show l+1+j ≠ 4 by omega, show l+1+j ≠ 5 by omega,
        hu, min_eq_right (by omega : m (j+1) ≤ pad (m 0))]
  · simp
  simp

def entryCost (l : ℕ) := moveTime l + num 30 + (num 23 + num 4*padded)

theorem initialize_input (l : ℕ) (hl : 6 ≤ l) (S : Finset Key) :
    ∃ p : Block, ∀ m, Bits m → ∃ u, p.Runs m u (entryCost l (m 0)) ∧
      Matches S l (encoded m) u layout ∧ u 3 = l+1 ∧ u 1 = l+1+pad (m 0) := by
  obtain ⟨p,hp⟩ := protect l hl 5 le_rfl
  refine ⟨p.seq enter,fun m hm => ?_⟩
  obtain ⟨t,ht,g⟩ := hp m hm
  obtain ⟨u,hu,ku,h3,h1⟩ := g.enter hl hm S
  refine ⟨u,(ht.seq hu).weaken ?_,ku,h3,h1⟩
  simp only [entryCost,add_eval,mul_eval,num_eval,padded_eval]
  omega

end ErdosNesetrilDelta4.RAM.Block
