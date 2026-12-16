module

public import ErdosNesetrilDelta4.RAMQueries

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset Board
open scoped Classical

variable {W : Input → Type*} {D : Domain W} {b : ∀ w, Board (W w)}
  [∀ w, Fintype (W w)] [∀ w, LinearOrder (W w)]

lemma Recorded.patch (h : D.Recorded b) (u : D.Env) {q : ∀ w, Fin 8 → W w} (f : D.Tuple q) :
    Test (fun w => (b w).patch (q w)) := by
  unfold Board.patch
  refine (Test.allFixed fun i => h.live _ (f i)).both
    ((Test.allFixed fun i => Test.allFixed fun j =>
      (D.eq (f i) (f j)).imp (Test.constant (i = j))).both ?_)
  refine (Test.allFixed fun i => Test.allFixed fun j =>
    (Test.constant (Patch.linked i j)).imp (h.edge _ (f i) _ (f j))).both ?_
  refine (Test.allFixed fun i => Test.allFixed fun j =>
    (Test.constant (i ≠ 4)).imp ((Test.constant (j ≠ 4)).imp
      ((h.edge _ (f i) _ (f j)).imp (Test.constant (Patch.linked i j))))).both ?_
  exact Test.anyFixed fun i =>
    h.sites u.toRoom _ (u.order.name u.toRoom (f (Patch.row i)) (f (Patch.col i)))

lemma Recorded.patchPeel (h : D.Recorded b) (u : D.Env)
    {q : ∀ w, Fin 8 → W w} (f : D.Tuple q) :
    D.Recorded (fun w => (b w).patchPeel (q w)) := by
  apply Recorded.make u.toRoom
  · exact h.live
  · exact h.edge
  unfold Board.patchPeel
  apply (h.sites u.toRoom).filter
  intro _ a
  exact (Test.anyFixed fun i => u.toRoom.grid.eq a
    (u.order.name u.toRoom (f (Patch.row i)) (f (Patch.col i)))).neg

lemma Recorded.child (h : D.Recorded b) (u : D.Env) : D.Recorded (fun w => (b w).child) := by
  let r := u.toRoom
  have t := h.sites r
  unfold Board.child
  apply u.order.selectBoard
  · intro q f
    have a := u.order.name r (f 0) (f 1)
    exact (t _ a).both ((h.count r a).lt (.const 20))
  · intro q f
    apply Recorded.make r
    · exact h.live
    · exact h.edge
    exact t.erase (u.order.name r (f 0) (f 1))
  apply u.order.selectBoard
  · intro q f
    exact (t _ (u.order.name r (f 0) (f 1))).both
      ((h.edge _ (f 0) _ (f 2)).both (h.edge _ (f 1) _ (f 2)))
  · intro q f
    apply Recorded.make r
    · exact h.live
    · exact h.edge
    have z := ((SetOf.single (u.order.name r (f 1) (f 2))).insert
      (u.order.name r (f 0) (f 2))).insert (u.order.name r (f 0) (f 1))
    exact fun _ a => ((t _ a).both (z _ a).neg).congr fun _ => mem_sdiff.symm
  apply u.order.selectBoard
  · intro q f
    unfold Board.free
    refine (h.live _ (f 0)).both ?_
    apply r.grid.allQ
    exact fun _ a => (t _ a).imp (r.endpoint a (f 0)).neg
  · intro q f
    unfold Board.dropOne
    apply u.reset (h.live.erase (f 0))
    exact fun _ a _ c => (D.eq a (f 0)).neg.both
      ((D.eq c (f 0)).neg.both (h.edge _ a _ c))
  apply u.order.selectBoard
  · intro q f
    exact (h.live _ (f 0)).both ((h.live _ (f 1)).both ((D.eq (f 0) (f 1)).neg.both
      ((h.edge _ (f 0) _ (f 1)).neg.both (((D.card (h.near (f 0))).le (.const 3)).both
        ((D.card (h.near (f 1))).le (.const 3))))))
  · intro q f
    unfold Board.add
    apply u.reset h.live
    exact fun _ a _ c => (h.edge _ a _ c).either
      (((D.eq a (f 0)).both (D.eq c (f 1))).either ((D.eq a (f 1)).both (D.eq c (f 0))))
  apply u.order.selectBoard (fun _ f => h.hubs f) (fun _ f => h.bridge u f)
  exact u.order.selectBoard (fun _ f => h.patch u f) (fun _ f => h.patchPeel u f) h

lemma Recorded.level (h : D.Recorded b) (u : D.Env) {a : Input → ℕ} (ha : Easy a) :
    D.Recorded (fun w => Board.child^[a w] (b w)) :=
  iterateRecords (X := fun w => Board (W w)) (step := fun _ => Board.child) u.toRoom.store
    (fun _ => Board.packed) (fun _ => Board.load) (fun _ x => Board.load_packed (b := x))
    D.Recorded (fun _ hb => hb) (fun _ hp => u.toRoom.load hp) ha h (fun _ g => g.child u)

end ErdosNesetrilDelta4.RAM.Domain
