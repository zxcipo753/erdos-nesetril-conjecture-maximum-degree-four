module

public import ErdosNesetrilDelta4.RAMChoices

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset Board
open scoped Classical

variable {W : Input → Type*} {D : Domain W} {b : ∀ w, Board (W w)}
  {x y : ∀ w, W w} {s : ∀ w, Finset (W w)} {e : ∀ w, W w → W w → Prop}

lemma Recorded.live (h : D.Recorded b) : D.SetOf (fun w => (b w).live) :=
  fun _ a => (h 0 _ a _ a).congr fun _ => by simp [packed]

lemma Recorded.edge (h : D.Recorded b) : D.Binary (fun w => (b w).edge) :=
  fun _ a _ c => (h 1 _ a _ c).congr fun _ => by simp [packed]

lemma Recorded.make (r : D.Room) (a : D.SetOf (fun w => (b w).live))
    (g : D.Binary (fun w => (b w).edge))
    (t : r.grid.SetOf (fun w => (b w).sites)) : D.Recorded b := by
  intro i x hx y hy
  by_cases u : i = 0
  · exact (a _ hx).congr fun _ => by simp [packed,u]
  by_cases v : i = 1
  · exact (g _ hx _ hy).congr fun _ => by simp [packed,v]
  exact (t _ (r.pair hx hy)).congr fun _ => by simp [packed,u,v]

variable [∀ w, Fintype (W w)]

lemma Recorded.sites (h : D.Recorded b) (r : D.Room) :
    r.grid.SetOf (fun w => (b w).sites) := by
  intro p hp
  obtain ⟨a,c⟩ := r.proj hp
  exact (h 2 _ a _ c).congr fun _ => by simp [packed,show (2 : Fin 32) ≠ 1 by decide,
    show (2 : Fin 32) ≠ 0 by decide]

lemma Room.load (r : D.Room) {p : ∀ w, Planes (W w) 32} (h : D.Signals p) :
    D.Recorded (fun w => Board.load (p w)) := by
  apply Recorded.make r
  · exact fun _ a => (h 0 _ a _ a).congr fun _ => by simp [Board.load]
  · exact h 1
  intro _ a
  exact (h 2 _ (r.proj a).1 _ (r.proj a).2).congr fun _ => by simp [Board.load]

lemma Recorded.near (h : D.Recorded b) (a : D.Value x) :
    D.SetOf (fun w => (b w).near (x w)) :=
  fun _ c => (h.edge _ a _ c).congr fun _ => (mem_filter_univ _).symm

lemma Room.endpoint (r : D.Room) {z : ∀ w, W w × W w} (p : r.grid.Value z)
    (a : D.Value x) : Test (fun w => Board.endpoint (z w) (x w)) :=
  (D.eq a (r.proj p).1).either (D.eq a (r.proj p).2)

lemma Recorded.conflict (h : D.Recorded b) (r : D.Room) :
    r.grid.Edges (fun w => (b w).conflict) := by
  intro u a v c
  refine ((h.sites r _ a).both ((h.sites r _ c).both ((r.grid.eq a c).neg.both ?_)))
  apply D.existsQ
  intro i hi
  refine (r.endpoint a hi).both ?_
  apply D.existsQ
  intro j hj
  exact (r.endpoint c hj).both ((D.eq hi hj).either
    ((h.edge _ hi _ hj).either (h.edge _ hj _ hi)))

lemma Recorded.count (h : D.Recorded b) (r : D.Room) {z : ∀ w, W w × W w}
    (a : r.grid.Value z) : Easy (fun w => (b w).count (z w)) :=
  r.grid.card ((h.sites r).contactsQ (h.conflict r) a)

variable [∀ w, LinearOrder (W w)]

structure Env (D : Domain W) : Prop extends Room D where
  order : D.Ordered

lemma Env.reset (u : D.Env) (a : D.SetOf s) (g : D.Binary e) :
    D.Recorded (fun w => Board.reset (s w) (e w)) := by
  apply Recorded.make u.toRoom
  · exact a
  · exact g
  intro _ h
  obtain ⟨l,k⟩ := u.toRoom.proj h
  exact ((u.order.lt l k).both (g _ l _ k)).congr fun _ => by simp [Board.reset]

lemma Recorded.common (h : D.Recorded b) (a : D.Value x) (c : D.Value y) :
    D.SetOf (fun w => (b w).common (x w) (y w)) := (h.near a).inter (h.near c)

lemma Recorded.exterior (h : D.Recorded b) {q : ∀ w, Fin 2 → W w} (f : D.Tuple q) :
    D.SetOf (fun w => (b w).exterior (q w)) := by
  have z := ((SetOf.single (f 1)).insert (f 0)).union (h.common (f 0) (f 1))
  exact fun _ a => ((h.live _ a).both (z _ a).neg).congr fun _ => mem_sdiff.symm

lemma Recorded.hubs (h : D.Recorded b) {q : ∀ w, Fin 2 → W w} (f : D.Tuple q) :
    Test (fun w => (b w).hubs (q w)) := by
  have k := D.card (h.common (f 0) (f 1))
  refine (h.live _ (f 0)).both ((h.live _ (f 1)).both
    ((D.eq (f 0) (f 1)).neg.both (((Easy.const 3).le k).both ?_)))
  apply D.allQ
  intro _ a
  apply D.allQ
  intro _ c
  have e := D.card (h.common a c)
  exact (h.live _ a).imp ((h.live _ c).imp ((D.eq a c).neg.imp
    (((Easy.const 3).le e).imp (k.le e))))

lemma Recorded.bridge (h : D.Recorded b) (u : D.Env)
    {q : ∀ w, Fin 2 → W w} (f : D.Tuple q) :
    D.Recorded (fun w => (b w).bridge (q w)) := by
  have s := h.exterior f
  unfold Board.bridge
  apply u.reset s
  intro _ a _ c
  exact (s _ a).both ((s _ c).both ((h.edge _ a _ c).either
    (((h.edge _ (f 0) _ a).both (h.edge _ (f 1) _ c)).either
      ((h.edge _ (f 0) _ c).both (h.edge _ (f 1) _ a)))))

end ErdosNesetrilDelta4.RAM.Domain
