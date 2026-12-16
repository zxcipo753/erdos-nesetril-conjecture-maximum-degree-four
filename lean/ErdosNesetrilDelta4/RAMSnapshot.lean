module

public import ErdosNesetrilDelta4.RAMPlanes

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset
open scoped Classical

abbrev Snapshot (α : Type*) := Search.RunState α 10

namespace Snapshot

variable {α : Type*}

def finished (s : Snapshot α) : Prop := Sum.isLeft s = true

def holes (s : Snapshot α) : Finset α := Sum.elim (fun _ => ∅) Prod.fst s

def groups (s : Snapshot α) (x : α) : Groups α 10 :=
  Sum.elim id (fun p => p.2 x) s

def slot (j : Fin 10) : Fin 16 := ⟨j.val+2,by omega⟩

def plane (s : Snapshot α) : Planes α 16 :=
  fun i x y => if i = 0 then finished s else if i = 1 then y ∈ holes s
    else y ∈ groups s x ⟨(i.val-2)%10,by omega⟩

lemma plane_slot (s : Snapshot α) (j : Fin 10) (x y : α) :
    plane s (slot j) x y ↔ y ∈ groups s x j := by
  have h : (slot j) ≠ 0 := by fin_cases j <;> decide
  have k : (slot j) ≠ 1 := by fin_cases j <;> decide
  rw [plane,ite_eq_right h,ite_eq_right k]
  simp only [slot,Nat.add_sub_cancel,Nat.mod_eq_of_lt j.isLt,Fin.eta]

noncomputable def unpack [Fintype α] (d : α) (p : Planes α 16) : Snapshot α :=
  let t := fun x j => univ.filter fun y => p (slot j) x y
  if p 0 d d then .inl (t d) else .inr (univ.filter (p 1 d),t)

lemma unpack_plane [Fintype α] (d : α) (s : Snapshot α) : unpack d (plane s) = s := by
  have he (x : α) : (fun j => univ.filter fun y => plane s (slot j) x y) = groups s x := by
    funext j
    ext y
    rw [mem_filter_univ,plane_slot]
  have hm : univ.filter (plane s 1 d) = holes s := by
    ext y
    simp [plane]
  have he' : (fun x j => univ.filter fun y => plane s (slot j) x y) = groups s := funext he
  unfold unpack
  dsimp only
  rw [hm,show plane s 0 d d = finished s from ite_eq_left rfl]
  simp only [he,he']
  rcases s with b|⟨a,t⟩
  · simp [finished,groups]
  · simp [finished,holes]
    funext x
    rfl

end Snapshot

open Snapshot

variable {W : Input → Type*} {D : Domain W}
  {s t : ∀ w, Snapshot (W w)} {A : ∀ w, Finset (W w)}
  {T : ∀ w, W w → Groups (W w) 10} {B : ∀ w, Groups (W w) 10}

def Seen (D : Domain W) (s : ∀ w, Snapshot (W w)) : Prop :=
  D.Signals (fun w => plane (s w))

lemma origin (D : Domain W) : D.Value (fun w => D.get w 0) :=
  D.read (.const 0) D.pos

lemma Seen.done (h : D.Seen s) : Test (fun w => finished (s w)) :=
  (h 0 _ D.origin _ D.origin).congr fun _ => by simp [plane]

lemma Seen.set (h : D.Seen s) : D.SetOf (fun w => holes (s w)) :=
  fun _ hy => (h 1 _ D.origin _ hy).congr fun _ => by simp [plane]

lemma Seen.table (h : D.Seen s) : D.TableQ (fun w => groups (s w)) :=
  fun _ hx i _ hy => (h (slot i) _ hx _ hy).congr fun _ => plane_slot _ _ _ _

lemma Seen.make (d : Test (fun w => finished (s w))) (u : D.SetOf (fun w => holes (s w)))
    (g : D.TableQ (fun w => groups (s w))) : D.Seen s := by
  intro i x hx y hy
  by_cases a : i = 0
  · exact d.congr fun _ => by simp [plane,a]
  by_cases b : i = 1
  · exact (u _ hy).congr fun _ => by simp [plane,b]
  exact (g _ hx ⟨(i.val-2)%10,by omega⟩ _ hy).congr fun _ => by simp [plane,a,b]

lemma Seen.left (h : D.Parts B) : D.Seen (fun w => .inl (B w)) :=
  Seen.make (by simpa [finished] using Test.constant True) (SetOf.empty D) (fun _ _ => h)

lemma Seen.right (h : D.SetOf A) (g : D.TableQ T) :
    D.Seen (fun w => .inr (A w,T w)) :=
  Seen.make (by simpa [finished] using Test.constant False) h g

lemma Seen.start {x : ∀ w, W w} (hx : D.Value x) (h : D.Parts B) :
    D.Seen (fun w => Search.start (x w) (B w)) := Seen.right (SetOf.single hx) fun _ _ => h

lemma Seen.branch {p : Input → Prop} [DecidablePred p] (hp : Test p)
    (h : D.Seen s) (g : D.Seen t) :
    D.Seen (fun w => if p w then s w else t w) := by
  intro i x hx y hy
  exact (hp.branch (h i _ hx _ hy) (g i _ hx _ hy)).congr fun _ => by dsimp only; split <;> rfl

lemma Parts.branch {p : Input → Prop} [DecidablePred p] (hp : Test p)
    (h : D.Parts B) {C : ∀ w, Groups (W w) 10} (g : D.Parts C) :
    D.Parts (fun w => if p w then B w else C w) := by
  intro i x hx
  exact (hp.branch (h i _ hx) (g i _ hx)).congr fun _ => by dsimp only; split <;> rfl

variable [∀ w, Fintype (W w)]

lemma unpack_ok {p : ∀ w, Planes (W w) 16} (h : D.Signals p) :
    D.Seen (fun w => unpack (D.get w 0) (p w)) := by
  let d := fun w => D.get w 0
  let T := fun w x j => univ.filter fun y => p w (slot j) x y
  have ht : D.TableQ T := fun _ hx j _ hy =>
    (h _ _ hx _ hy).congr fun _ => (mem_filter_univ _).symm
  have u : D.SetOf (fun w => univ.filter (p w 1 (d w))) :=
    fun _ hy => (h 1 _ D.origin _ hy).congr fun _ => (mem_filter_univ _).symm
  exact Seen.branch (h 0 _ D.origin _ D.origin) (Seen.left (ht _ D.origin)) (Seen.right u ht)

end ErdosNesetrilDelta4.RAM.Domain
