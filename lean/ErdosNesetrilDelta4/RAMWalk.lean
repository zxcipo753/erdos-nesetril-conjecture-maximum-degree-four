module

public import ErdosNesetrilDelta4.RAMClock

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset Board SimpleGraph
open scoped Classical

variable {W : Input → Type*} {D : Domain W}
  [∀ w, Fintype (W w)] [∀ w, LinearOrder (W w)]

noncomputable def Room.finish (r : D.Room) (w : Input) (b : Board (W w)) : Ink (W w) :=
  letI : ∀ u, LinearOrder (W u × W u) :=
    fun u => LinearOrder.lift' (r.grid.key u) (r.grid.injective u)
  r.grid.solution w b.conflict

omit [∀ w, LinearOrder (W w)] in
lemma Recorded.finish (r : D.Room) {b : ∀ w, Board (W w)} (h : D.Recorded b) :
    r.grid.Paints (fun w => r.finish w (b w)) := by
  let : ∀ w, LinearOrder (W w × W w) :=
    fun w => LinearOrder.lift' (r.grid.key w) (r.grid.injective w)
  have a : r.grid.Ready (fun w => (b w).conflict) :=
    ⟨fun _ _ _ => Iff.rfl,h.conflict r,fun w =>
      (Nat.mul_le_mul_right _ (by decide : 32 ≤ 64)).trans (r.space w)⟩
  exact a.solution

def height (D : Domain W) (w : Input) := (2*D.width w + 1)^3

omit [∀ w, Fintype (W w)] [∀ w, LinearOrder (W w)] in
lemma height_ok (D : Domain W) : Easy D.height :=
  (((Easy.const 2).mul D.size).add (.const 1)).pow 3

noncomputable def Room.back (r : D.Room) (w : Input) (b : Board (W w)) (j : ℕ)
    (v : Ink (W w)) :=
  let p := Board.child^[D.height w - (j+1)] b
  Board.restore (r.grid.key w) p p.child v

noncomputable def Room.walk (r : D.Room) (w : Input) (b : Board (W w)) (j : ℕ) : Ink (W w) :=
  Nat.rec (motive := fun _ => Ink (W w)) (r.finish w (Board.child^[D.height w] b))
    (r.back w b) j

noncomputable def Env.solve (u : D.Env) (w : Input) (b : Board (W w)) : Ink (W w) :=
  u.toRoom.walk w b (D.height w)

lemma Recorded.solve (u : D.Env) {b : ∀ w, Board (W w)} (h : D.Recorded b) :
    u.toRoom.grid.Paints (fun w => u.solve w (b w)) := by
  let r := u.toRoom
  refine r.timed D.height_ok r.clock (fun w => r.walk w (b w))
    (fun w => r.back w (b w)) ((h.level u D.height_ok).finish r) ?_ (fun _ _ => rfl)
  intro i hi z hz
  have p := h.level u (D.height_ok.sub (hi.add (.const 1)))
  exact p.restore r (p.child u) hz

/-- A terminal profile and the return contract for one call. -/
def Terminal {α : Type*} [Fintype α] (b : Board α) : Prop :=
  (∀ z, b.conflict.degree z ≤ 24) ∧
  ∀ Q : Finset (α × α), b.conflict.IsClique (Q : Set (α × α)) →
    (∑ z ∈ Q, reciprocal 10 (b.conflict.degree z)) ≤ 8/5

def Trace {α : Type*} [Fintype α] [LinearOrder α] (b : Board α) (n : ℕ) : Prop :=
  Terminal (Board.child^[n] b) ∧
  ∀ j < n, (Board.child^[j] b).Extends (Board.child^[j+1] b)

lemma Trace.step {α : Type*} [Fintype α] [LinearOrder α] {b : Board α} {n : ℕ}
    (h : Trace b.child n) (e : b.Extends b.child) : Trace b (n+1) := by
  refine ⟨by rw [Function.iterate_succ_apply]; exact h.1,?_⟩
  rintro (_|j) hj
  · exact e
  rw [Function.iterate_succ_apply Board.child j,
    Function.iterate_succ_apply Board.child (j+1) b]
  exact h.2 j (by omega)

lemma Trace.stop {α : Type*} [Fintype α] [LinearOrder α] {b : Board α}
    (h : Terminal b) (e : b.child = b) (n : ℕ) : Trace b n := by
  unfold Trace
  simp only [Function.iterate_fixed e]
  exact ⟨h,fun _ _ => same b⟩

lemma Env.correct (u : D.Env) (w : Input) {b : Board (W w)}
    (h : Trace b (D.height w)) : b.Good (u.solve w b) := by
  let r := u.toRoom
  have finish (p : Board (W w)) (hp : Terminal p) : p.Good (r.finish w p) := by
    let : ∀ u, LinearOrder (W u × W u) :=
      fun u => LinearOrder.lift' (r.grid.key u) (r.grid.injective u)
    exact (r.grid.solution_ok w p.conflict hp.1 hp.2).mono (subset_univ _)
  have run (j : ℕ) (hj : j ≤ D.height w) :
      (Board.child^[D.height w-j] b).Good (r.walk w b j) := by
    induction j with
    | zero => exact finish _ h.1
    | succ j ih =>
      let m := D.height w - (j+1)
      have a : m < D.height w := by unfold m; omega
      have k := h.2 m a
      have e : D.height w - j = m+1 := by unfold m; omega
      have g := ih (by omega)
      rw [e] at g
      rw [Function.iterate_succ_apply'] at g k
      exact k.ok (r.grid.injective w) g
  have f := run _ le_rfl
  rw [Nat.sub_self,Function.iterate_zero_apply] at f
  exact f

end ErdosNesetrilDelta4.RAM.Domain
