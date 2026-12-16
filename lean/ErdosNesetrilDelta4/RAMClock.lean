module

public import ErdosNesetrilDelta4.RAMRestore

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset Board
open scoped Classical

variable {W : Input → Type*} {D : Domain W}

def swatch {α : Type*} (v : Ink α) : Planes α 32 :=
  fun i x y => (v (x,y)).val = i.val

noncomputable def unroll {α : Type*} (p : Planes α 32) : Ink α :=
  fun e => pickColor (univ.filter fun i : Fin 20 =>
    p ⟨i.val,i.isLt.trans (by decide)⟩ e.1 e.2)

lemma unroll_swatch {α : Type*} (v : Ink α) : unroll (swatch v) = v := by
  funext e
  have eq : (univ.filter fun i : Fin 20 =>
      swatch v ⟨i.val,i.isLt.trans (by decide)⟩ e.1 e.2) = {v e} := by
    ext i
    simp [swatch,Fin.ext_iff,eq_comm]
  exact (congrArg pickColor eq).trans (pick_single _)

noncomputable def spool (D : Domain W) (w : Input) (j : ℕ) (v : Ink (W w)) : Vector :=
  fun i => if i = 0 then j else D.save w (swatch v) (i-1)

noncomputable def unspool (D : Domain W) (w : Input) (f : Vector) : Ink (W w) :=
  unroll (D.fetch w (fun i => f (i+1)))

lemma unpack_spool (D : Domain W) (w : Input) (j : ℕ) (v : Ink (W w)) :
    D.unspool w (D.spool w j v) = v := by
  simp only [unspool,spool,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
    fetch_save,unroll_swatch]

lemma Room.spool (r : D.Room) {v : ∀ w, Ink (W w)} (g : r.grid.Paints v) {a : Input → ℕ}
    (ha : Easy a) : Reads (fun w => D.spool w (a w) (v w)) := by
  have hp : D.Signals (fun w => swatch (v w)) :=
    fun i _ x _ y => (g _ (r.pair x y)).val.eq (.const i.val)
  intro i hi ht
  exact hi.isZero.choose ha (hp.save _ (hi.sub (.const 1)) fun w => by have := ht w; omega)

variable [∀ w, Fintype (W w)]

lemma Room.unspool (r : D.Room) {F : Input → Vector} (h : Reads F) :
    r.grid.Paints (fun w => D.unspool w (F w)) := by
  intro x hx
  obtain ⟨a,b⟩ := r.proj hx
  let p := fun w => D.fetch (t := 32) w (fun i => F w (i+1))
  let s := fun w => univ.filter fun i : Fin 20 =>
    p w ⟨i.val,i.isLt.trans (by decide)⟩ (x w).1 (x w).2
  have hs : Fixed s := by
    apply Fixed.finiteSet
    intro i
    let j : Fin 32 := ⟨i.val,i.isLt.trans (by decide)⟩
    have t := (address j a b).add (.const 1)
    have bd (w : Input) : D.addr w j (x w).1 (x w).2 + 1 < w.N := by
      have lo := D.addr_lt w j (x w).1 (x w).2
      have u := r.space w
      have ge : (D.width w + 1)^2 ≤ (D.width w * D.width w + 1)^2 :=
        Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_mul_of_pos_right _ (D.pos w))) _
      have := D.pos w
      nlinarith
    exact ((h _ t bd).eq (.const 1)).congr fun w => by simp [s, p, fetch, j]
  exact hs.map pickColor

/-- Recover the parent at time j by replaying its reductions. This trades
a polynomial number of additional instructions for a single saved table. -/
theorem Room.timed (r : D.Room) {a : Input → ℕ} (ha : Easy a)
    (hb : ∀ w, a w ≤ w.N) (v : ∀ w, ℕ → Ink (W w))
    (g : ∀ w, ℕ → Ink (W w) → Ink (W w))
    (init : r.grid.Paints (fun w => v w 0))
    (advanceOne : ∀ i, Easy i → ∀ z, r.grid.Paints z → r.grid.Paints (fun w => g w (i w) (z w)))
    (eq : ∀ w j, v w (j+1) = g w j (v w j)) :
    r.grid.Paints (fun w => v w (a w)) := by
  let V := fun w j => D.spool w j (v w j)
  let G := fun w (f : Vector) => D.spool w (f 0+1) (g w (f 0) (D.unspool w f))
  have hh : Reads (fun w => V w (a w)) := by
    apply Reads.iteration (V := V) (G := G) ha (r.spool init (.const 0))
    · intro f hf
      have k := hf _ (Easy.const 0) (fun w => w.pos)
      exact r.spool (advanceOne _ k _ (r.unspool hf)) (k.add (.const 1))
    · intro w j
      have ez : V w j 0 = j := ite_eq_left rfl
      unfold G
      rw [ez]
      simp only [V,unpack_spool,eq]
    · intro w j hj i _
      have := hb w
      have := w.two
      unfold V Domain.spool save bit
      split_ifs <;> omega
    intro w j i hi
    have pos := w.two
    have hn (k : Fin 32) (x y : W w) : D.addr w k x y ≠ i-1 := by
      have lo := D.addr_lt w k x y
      have u := r.space w
      have ge : (D.width w + 1)^2 ≤ (D.width w * D.width w + 1)^2 :=
        Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_mul_of_pos_right _ (D.pos w))) _
      nlinarith [D.pos w,Nat.sub_add_cancel (show 1 ≤ i by omega)]
    simp [V,Domain.spool,save,bit,hn,show i ≠ 0 by omega]
  have g' := r.unspool hh
  simpa only [V,unpack_spool] using g'

end ErdosNesetrilDelta4.RAM.Domain
