module

public import ErdosNesetrilDelta4.RAMTurns

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset SimpleGraph
open scoped Classical

variable {α : Type*} {β : Type*}

def Fixed (f : Input → α) := ∀ i, Test (fun w => f w = i)

lemma Fixed.const (i : α) : Fixed (fun _ => i) := fun j => Test.constant (i = j)

lemma Fixed.inspect [Fintype α] {f : Input → α} (h : Fixed f)
    {p : Input → α → Prop} (hp : ∀ i, Test (fun w => p w i)) :
    Test (fun w => p w (f w)) :=
  (Test.anyFixed (P := fun w i => f w = i ∧ p w i) (fun i =>
    (h i).both (hp i))).congr fun _ => by simp

lemma Fixed.map [Fintype α] {f : Input → α} (h : Fixed f) (g : α → β) :
    Fixed (fun w => g (f w)) :=
  fun j => h.inspect (p := fun _ i => g i = j) (fun _ => Test.constant _)

lemma Fixed.choose {f g : Input → α} {P : Input → Prop} [DecidablePred P] (p : Test P)
    (h : Fixed f) (k : Fixed g) : Fixed (fun w => if P w then f w else g w) :=
  fun j => (p.branch (h j) (k j)).congr fun _ => by dsimp only; split <;> rfl

lemma Fixed.finiteSet [Fintype α] {s : Input → Finset α}
    (h : ∀ i, Test (fun w => i ∈ s w)) : Fixed s :=
  fun u => (Test.allFixed (P := fun w i => i ∈ s w ↔ i ∈ u)
    fun i => (h i).iff (Test.constant _)).congr fun _ => Finset.ext_iff.symm

lemma Fixed.fin {t : ℕ} {f : Input → Fin t} (h : Easy (fun w => (f w).val)) : Fixed f :=
  fun i => (h.eq (.const i.val)).congr fun _ => Fin.val_inj

lemma Fixed.val {t : ℕ} {f : Input → Fin t} (h : Fixed f) : Easy (fun w => (f w).val) := by
  let g := fun w (i : Fin t) => if f w = i then i.val else 0
  exact (Easy.fixedSum (F := g) fun i =>
    (h i).choose (.const i.val) (.const 0)).congr fun _ => by simp [g]

namespace Domain

variable {W : Input → Type*} {D : Domain W}
  {U : ∀ w, Finset (W w)} {B : ∀ w, Groups (W w) 10}
  {c : ∀ w, W w → Fin 20} {x : ∀ w, W w}

def Paints (D : Domain W) (c : ∀ w, W w → Fin 20) :=
  ∀ x, D.Value x → Fixed (fun w => c w (x w))

lemma Paints.pair (h : D.Paints c) (s : D.SetOf U) :
    D.Parts (fun w => Search.paired (t := 10) (U w) (c w)) := by
  intro i y hy
  exact ((s _ hy).both ((h _ hy).map (fun k => ((@finProdFinEquiv 2 10).symm k).2) i)).congr
    fun _ => by simp only [Search.paired,mem_filter]

lemma Parts.owner [∀ w, LinearOrder (W w)] (h : D.Parts B) (a : D.Value x) :
    Fixed (fun w => Search.owner (by decide : 1 ≤ 10) (B w) (x w)) := by
  let s := fun w => univ.filter fun i => x w ∈ B w i
  have hs : Fixed s := Fixed.finiteSet fun i =>
    (h i _ a).congr fun _ => by simp only [s,mem_filter_univ]
  exact hs.map (fun a => if hn : a.Nonempty then a.min' hn else (0 : Fin 10))

variable [∀ w, Fintype (W w)] [∀ w, LinearOrder (W w)]
  {H : ∀ w, SimpleGraph (W w)} [∀ w, DecidableRel (H w).Adj]

lemma Ready.paint (r : D.Ready H) (h : D.Parts B) :
    D.Paints (fun w => Search.paint (H w) (by decide : 1 ≤ 10) (B w)) := by
  intro v hv j
  apply (h.owner hv).inspect
    (p := fun w i => finProdFinEquiv (Search.parity (H w) (B w i) (v w),i) = j)
  intro i
  have a := (h i).parity r.order r.twice r.graph hv
  exact (Fixed.fin a).map (fun p => finProdFinEquiv (p,i)) j

abbrev Stage (α : Type*) := Search.Prefix α 10

def Colored (D : Domain W) (p : ∀ w, Stage (W w)) :=
  D.SetOf (fun w => (p w).1) ∧ D.Paints (fun w => (p w).2)

lemma Ready.extend (r : D.Ready H) (hx : D.Value x)
    {p : ∀ w, Stage (W w)} (hp : D.Colored p) :
    D.Colored (fun w => Search.extend (H w) 24 (by decide : 1 ≤ 10) (x w) (p w)) := by
  have u := hp.1.insert hx
  have k := (Easy.const (24/2+1)).mul (D.card u)
  have c := r.paint (r.result u hx (hp.2.pair hp.1) k)
  have t := hp.1 _ hx
  constructor
  · apply (hp.1.select t u).transport
    intro w
    unfold Search.extend
    dsimp only
    split <;> rfl
  intro y hy j
  apply (t.branch (hp.2 _ hy j) (c _ hy j)).congr
  intro w
  simp only [Search.extend,Search.cache_eq]
  split <;> rfl

end Domain
end ErdosNesetrilDelta4.RAM
