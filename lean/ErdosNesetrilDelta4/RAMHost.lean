module

public import ErdosNesetrilDelta4.RAMGrid

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset SimpleGraph
open scoped Classical

/-- A live vertex mask, the complete host relation and the active sites.
Inactive host links still participate in conflict tests. -/
structure Board (α : Type*) where
  live : Finset α
  edge : α → α → Prop
  sites : Finset (α × α)

namespace Board

variable {α : Type*} (b : Board α)

def name [LinearOrder α] (x y : α) := (min x y,max x y)

lemma swap [LinearOrder α] (x y : α) : name x y = name y x := by
  rw [name,name,min_comm,max_comm]

def endpoint (e : α × α) (x : α) := x = e.1 ∨ x = e.2

lemma endpoint_name [LinearOrder α] (a b x : α) :
    endpoint (name a b) x ↔ x = a ∨ x = b := by
  rcases le_total a b with h|h
  · simp [name,endpoint,min_eq_left h,max_eq_right h]
  simp [name,endpoint,min_eq_right h,max_eq_left h,or_comm]

def conflict : SimpleGraph (α × α) where
  Adj a c := a ∈ b.sites ∧ c ∈ b.sites ∧ a ≠ c ∧
    ∃ x, endpoint a x ∧ ∃ y, endpoint c y ∧ (x = y ∨ b.edge x y ∨ b.edge y x)
  symm := ⟨by
    rintro a c ⟨ha,hc,hn,x,hx,y,hy,h⟩
    exact ⟨hc,ha,hn.symm,y,hy,x,hx,h.imp Eq.symm Or.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

def packed : Domain.Planes α 32 := fun i x y =>
  if i = 0 then x ∈ b.live else if i = 1 then b.edge x y else (x,y) ∈ b.sites

noncomputable def load [Fintype α] (p : Domain.Planes α 32) : Board α :=
  ⟨univ.filter fun x => p 0 x x,p 1,univ.filter fun e => p 2 e.1 e.2⟩

lemma load_packed [Fintype α] : load b.packed = b := by
  cases b
  simp only [load, packed, Board.mk.injEq]
  refine ⟨by ext x; simp,
    by funext x y; simp [packed, show (1 : Fin 32) ≠ 0 by decide],
    by ext ⟨x, y⟩; simp [show (2 : Fin 32) ≠ 0 by decide, show (2 : Fin 32) ≠ 1 by decide]⟩

variable [Fintype α] [LinearOrder α]

noncomputable def reset (s : Finset α) (e : α → α → Prop) : Board α :=
  ⟨s,e,univ.filter fun p => p.1 < p.2 ∧ e p.1 p.2⟩

noncomputable def near (a : α) := univ.filter (b.edge a)

noncomputable def common (a c : α) := b.near a ∩ b.near c

noncomputable def count (e : α × α) := (contacts b.conflict b.sites e).card

def low (q : Fin 2 → α) := name (q 0) (q 1) ∈ b.sites ∧ b.count (name (q 0) (q 1)) < 20

noncomputable def peel (q : Fin 2 → α) : Board α :=
  {b with sites := b.sites.erase (name (q 0) (q 1))}

def triangle (q : Fin 3 → α) := name (q 0) (q 1) ∈ b.sites ∧
  b.edge (q 0) (q 2) ∧ b.edge (q 1) (q 2)

noncomputable def triPeel (q : Fin 3 → α) : Board α :=
  {b with sites := b.sites \ {name (q 0) (q 1),name (q 0) (q 2),name (q 1) (q 2)}}

def free (q : Fin 1 → α) := q 0 ∈ b.live ∧ ∀ e ∈ b.sites, ¬endpoint e (q 0)

noncomputable def dropOne (q : Fin 1 → α) : Board α :=
  reset (b.live.erase (q 0)) (fun x y => x ≠ q 0 ∧ y ≠ q 0 ∧ b.edge x y)

def join (q : Fin 2 → α) := q 0 ∈ b.live ∧ q 1 ∈ b.live ∧ q 0 ≠ q 1 ∧
  ¬b.edge (q 0) (q 1) ∧ (b.near (q 0)).card ≤ 3 ∧ (b.near (q 1)).card ≤ 3

noncomputable def add (q : Fin 2 → α) : Board α :=
  reset b.live fun x y =>
    b.edge x y ∨ (x = q 0 ∧ y = q 1) ∨ (x = q 1 ∧ y = q 0)

def hubs (q : Fin 2 → α) :=
  q 0 ∈ b.live ∧ q 1 ∈ b.live ∧ q 0 ≠ q 1 ∧ 3 ≤ (b.common (q 0) (q 1)).card ∧
    ∀ i j, i ∈ b.live → j ∈ b.live → i ≠ j → 3 ≤ (b.common i j).card →
      (b.common (q 0) (q 1)).card ≤ (b.common i j).card

noncomputable def exterior (q : Fin 2 → α) :=
  b.live \ ({q 0,q 1} ∪ b.common (q 0) (q 1))

noncomputable def bridge (q : Fin 2 → α) : Board α :=
  reset (b.exterior q) fun x y => x ∈ b.exterior q ∧ y ∈ b.exterior q ∧
    (b.edge x y ∨ (b.edge (q 0) x ∧ b.edge (q 1) y) ∨ (b.edge (q 0) y ∧ b.edge (q 1) x))

def patch (q : Fin 8 → α) :=
  (∀ i, q i ∈ b.live) ∧ (∀ i j, q i = q j → i = j) ∧
  (∀ i j, Patch.linked i j → b.edge (q i) (q j)) ∧
  (∀ i j, i ≠ 4 → j ≠ 4 → b.edge (q i) (q j) → Patch.linked i j) ∧
  ∃ i, name (q (Patch.row i)) (q (Patch.col i)) ∈ b.sites

noncomputable def patchPeel (q : Fin 8 → α) : Board α :=
  {b with sites := b.sites.filter fun e =>
    ¬∃ i, e = name (q (Patch.row i)) (q (Patch.col i))}

end Board
end ErdosNesetrilDelta4.RAM
