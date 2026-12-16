module

public import ErdosNesetrilDelta4.RAMScore

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open SimpleGraph Finset
open scoped Classical

variable {W : Input → Type*} {D : Domain W} {U A : ∀ w, Finset (W w)}
  {B C : ∀ w, Groups (W w) 10} {x y z : ∀ w, W w}

def Parts (D : Domain W) (B : ∀ w, Groups (W w) 10) :=
  ∀ i, D.SetOf (fun w => B w i)

lemma Parts.update (h : D.Parts B) (i : Fin 10) (u : D.SetOf U) :
    D.Parts (fun w => Function.update (B w) i (U w)) := by
  intro j
  by_cases e : j = i
  · subst j
    simpa only [Function.update_self] using u
  simpa only [Function.update_of_ne e] using h j

variable [∀ w, LinearOrder (W w)]

lemma Parts.turn (h : D.Parts B) (i : Fin 10) (a : D.Value x) (b : D.Value y) :
    D.Parts (fun w => rotated (B w) i (x w) (y w)) :=
  h.update i (((h i).insert a).erase b)

lemma Parts.move (h : D.Parts B) (i j : Fin 10) (a : D.Value x) :
    D.Parts (fun w => shifted (B w) i j (x w)) :=
  (h.update i ((h i).insert a)).update j ((h j).erase a)

variable [∀ w, Fintype (W w)] {H : ∀ w, SimpleGraph (W w)} [∀ w, DecidableRel (H w).Adj]

lemma Ready.stateQ (r : D.Ready H) (u : D.SetOf U) (a : D.Value x) (h : D.Parts B) :
    Test (fun w => State (H w) (U w) (x w) (B w)) := by
  have free : Test (fun w => ∀ i, x w ∉ B w i) := Test.allFixed fun i => (h i _ a).neg
  have cover : Test (fun w => ∀ v, v ∈ U w ↔ v = x w ∨ ∃ i, v ∈ B w i) := by
    apply D.allQ
    intro v hv
    exact (u _ hv).iff ((D.eq hv a).either (Test.anyFixed fun i => h i _ hv))
  have unique : Test (fun w => ∀ v i j, v ∈ B w i → v ∈ B w j → i = j) := by
    apply D.allQ
    intro v hv
    exact Test.allFixed fun i => Test.allFixed fun j =>
      (h i v hv).imp ((h j v hv).imp (Test.constant (i = j)))
  have bi : Test (fun w => ∀ i, BipartiteOn (H w) (B w i)) :=
    Test.allFixed fun i => (h i).bip r.order r.twice r.graph
  refine ((u _ a).both (free.both (cover.both (unique.both bi)))).congr ?_
  intro w
  exact ⟨fun g => ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩,
    fun g => ⟨g.hole,g.free,g.cover,fun _ _ _ ha hb => g.unique ha hb,g.bi⟩⟩

lemma Ready.costQ (r : D.Ready H) (h : D.Parts B) :
    Easy (fun w => total (firstCost (H w)) (B w)) ∧
    Easy (fun w => total (edgesIn (H w)) (B w)) := by
  have e (i : Fin 10) := (h i).edges r.graph r.square
  exact ⟨Easy.fixedSum (F := fun w i => firstCost (H w) (B w i))
      (fun i => (e i).add (r.bonusQ (h i))),
    Easy.fixedSum (F := fun w i => edgesIn (H w) (B w i)) e⟩

lemma Ready.improves (r : D.Ready H) (u : D.SetOf U) (h : D.Parts B)
    (a : D.Value x) (g : D.Parts C) :
    Test (fun w => Search.Improves (H w) (U w) (B w) (x w) (C w)) := by
  obtain ⟨l,m⟩ := r.costQ h
  obtain ⟨n,p⟩ := r.costQ g
  exact (r.stateQ u a g).both ((n.le l).imp ((l.eq n).both (m.le p))).neg

variable {T : ∀ w, W w → Groups (W w) 10}

def TableQ (D : Domain W) (T : ∀ w, W w → Groups (W w) 10) :=
  ∀ x, D.Value x → D.Parts (fun w => T w (x w))

def TicketQ (D : Domain W) (P : ∀ w, Search.Ticket (W w) 10 → Prop) :=
  ∀ x, D.Value x → ∀ i y, D.Value y → ∀ j z, D.Value z →
    Test (fun w => P w (x w,i,y w,j,z w))

lemma Ready.enabled (r : D.Ready H) (u : D.SetOf U) (ha : D.SetOf A) (ht : D.TableQ T) :
    D.TicketQ (fun w => Search.enabled (H w) (U w) (A w) (T w)) := by
  intro x hx i y hy j z hz
  have b := ht _ hx
  have c := b.turn i hx hy
  exact (ha _ hx).both ((((b i).insert hx).bip r.order r.twice r.graph).either
    ((r.improves u b hy c).either (r.improves u b hy (c.move i j hz))))

lemma Ready.fresh (r : D.Ready H) (ha : D.SetOf A) (ht : D.TableQ T) :
    D.TicketQ (fun w => Search.fresh (H w) (A w) (T w)) := by
  intro x hx i y hy _ _ _
  have b := ht _ hx i
  have c := b.flood r.graph hy
  exact (ha _ hx).both ((b _ hy).both ((r.tightQ b c hx).both (c.disj ha)))

end ErdosNesetrilDelta4.RAM.Domain
