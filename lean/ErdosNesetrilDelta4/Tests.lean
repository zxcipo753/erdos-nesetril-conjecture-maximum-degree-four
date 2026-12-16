module

public import ErdosNesetrilDelta4.Parity
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.ProdSigma

@[expose] public section

namespace ErdosNesetrilDelta4.Search

open Finset SimpleGraph

variable {W : Type*} [LinearOrder W] {t : ℕ} {D : SimpleGraph W} [DecidableRel D.Adj]
  {S H U P : Finset W} {x : W} {B A : Groups W t}

scoped instance bip (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) :
    Decidable (BipartiteOn D S) :=
  decidable_of_iff (bipTest D S = true) bipTest_iff

scoped instance piece (D : SimpleGraph W) [DecidableRel D.Adj] (S P : Finset W) :
    Decidable (Piece D S P) :=
  decidable_of_iff (P ∈ components D S) (by rw [components_exact,mem_pieces])

scoped instance tight (D : SimpleGraph W) [DecidableRel D.Adj] (x : W) (S P : Finset W) :
    Decidable (Tight D x S P) :=
  decidable_of_iff (Piece D S P ∧ neighbors D P x = neighbors D S x ∧ (neighbors D S x).card = 2)
    (by
      simp only [neighbors_exact]
      exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.part,h.both,h.two⟩⟩)

scoped instance gain (D : SimpleGraph W) [DecidableRel D.Adj] (B A : Groups W t) :
    Decidable (NoGain D B A) :=
  decidable_of_iff ((costs D A).1 ≤ (costs D B).1 →
    (costs D B).1 = (costs D A).1 ∧ (costs D B).2 ≤ (costs D A).2)
      (by rw [costs_exact,costs_exact]; rfl)

variable [Fintype W]

scoped instance state (D : SimpleGraph W) [DecidableRel D.Adj]
    (S : Finset W) (x : W) (B : Groups W t) : Decidable (State D S x B) :=
  decidable_of_iff (x ∈ S ∧ (∀ i, x ∉ B i) ∧ (∀ z, z ∈ S ↔ z = x ∨ ∃ i, z ∈ B i) ∧
      (∀ z i j, z ∈ B i → z ∈ B j → i = j) ∧ ∀ i, BipartiteOn D (B i))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,fun z i j => h.2.2.2.1 z i j,h.2.2.2.2⟩,
      fun h => ⟨h.hole,h.free,h.cover,fun _ _ _ ha hb => h.unique ha hb,h.bi⟩⟩

/-- A scan compares the exchange and the exchange followed by a transfer. -/
abbrev Ticket (W : Type*) (t : ℕ) := W × Fin t × W × Fin t × W

def enumeration (W : Type*) [Fintype W] [LinearOrder W] : List W :=
  (univ : Finset W).sort (· ≤ ·)

def tickets (W : Type*) [Fintype W] [LinearOrder W] (t : ℕ) : List (Ticket W t) :=
  let v := enumeration W
  let g := enumeration (Fin t)
  v ×ˢ (g ×ˢ (v ×ˢ (g ×ˢ v)))

lemma all_tickets (a : Ticket W t) : a ∈ tickets W t := by
  obtain ⟨x,i,y,j,z⟩ := a
  simp only [tickets,enumeration,List.mem_product,mem_sort,mem_univ,and_self]

lemma ticket_count (W : Type*) [Fintype W] [LinearOrder W] (t : ℕ) :
    (tickets W t).length = Fintype.card W ^ 3 * t ^ 2 := by
  simp only [tickets,enumeration,List.length_product,length_sort,card_univ,Fintype.card_fin]
  ring

/-- The first accepted entry in the given order. -/
def scan {α : Type*} (L : List α) (test : α → Prop) [DecidablePred test] : Option α :=
  L.foldr (fun a b => if test a then some a else b) none

lemma hit {α : Type*} (L : List α) (test : α → Prop) [DecidablePred test] {x : α}
    (h : scan L test = some x) : test x := by
  induction L with
  | nil => simp [scan] at h
  | cons a L ih =>
    change (if test a then some a else scan L test) = some x at h
    split at h
    · rename_i ha
      exact Option.some.inj h ▸ ha
    · exact ih h

lemma miss {α : Type*} (L : List α) (test : α → Prop) [DecidablePred test]
    (h : scan L test = none) : ∀ x ∈ L, ¬test x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change (if test a then some a else scan L test) = none at h
    split at h
    · contradiction
    · rename_i ha
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ha
      exact ih h x hx

def Improves (D : SimpleGraph W) (S : Finset W) (B : Groups W t) (y : W)
    (A : Groups W t) : Prop := State D S y A ∧ ¬NoGain D B A

scoped instance (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) (B : Groups W t)
    (y : W) (A : Groups W t) : Decidable (Improves D S B y A) := by
  unfold Improves
  infer_instance

def enabled (D : SimpleGraph W) (S H : Finset W) (T : W → Groups W t)
    (r : Ticket W t) : Prop :=
  let (x,i,y,j,z) := r
  let B := T x
  let R := rotated B i x y
  x ∈ H ∧ (BipartiteOn D (insert x (B i)) ∨ Improves D S B y R ∨
    Improves D S B y (shifted R i j z))

scoped instance (D : SimpleGraph W) [DecidableRel D.Adj] (S H : Finset W)
    (T : W → Groups W t) (r : Ticket W t) : Decidable (enabled D S H T r) := by
  obtain ⟨x,i,y,j,z⟩ := r
  unfold enabled
  dsimp only
  infer_instance

def fresh (D : SimpleGraph W) [DecidableRel D.Adj] (H : Finset W) (T : W → Groups W t)
    (r : Ticket W t) : Prop :=
  let (x,i,y,_,_) := r
  let P := flood D (T x i) y
  x ∈ H ∧ y ∈ T x i ∧ Tight D x (T x i) P ∧ Disjoint P H

scoped instance (D : SimpleGraph W) [DecidableRel D.Adj] (H : Finset W)
    (T : W → Groups W t) (r : Ticket W t) : Decidable (fresh D H T r) := by
  obtain ⟨x,i,y,j,z⟩ := r
  unfold fresh
  dsimp only
  infer_instance

variable {L : Finset (Label W t)} {T : W → Groups W t}

lemma quiet (h : Census D U H L T)
    (noneFound : scan (tickets W t) (enabled D U H T) = none) :
    ∀ x ∈ H, Calm D U x (T x) := by
  intro x hx
  have no (i : Fin t) (y : W) (j : Fin t) (z : W) :=
    miss _ _ noneFound (x,i,y,j,z) (all_tickets _)
  refine ⟨h.valid x hx,?_,?_,?_⟩
  · intro i hb
    exact no i x i x ⟨hx,.inl hb⟩
  · intro i y hs
    by_contra hn
    exact no i y i x ⟨hx,.inr (.inl ⟨hs,hn⟩)⟩
  · intro i y j z hs
    by_contra hn
    exact no i y j z ⟨hx,.inr (.inr ⟨hs,hn⟩)⟩

lemma closed (h : Census D U H L T)
    (noneFound : scan (tickets W t) (fresh D H T) = none) :
    CompleteTests D H L T := by
  intro x hx i P hp
  rcases h.classify x hx i P hp.part with ⟨hd,_⟩|hh
  · obtain ⟨y,hy⟩ := hp.part.ne
    have hy' := hp.part.sub hy
    have heq := (flood_exact D hy').trans ((pieceAt_piece _ hy').same hp.part (mem_pieceAt hy') hy)
    have no := miss _ _ noneFound (x,i,y,i,x) (all_tickets _)
    exact (no ⟨hx,hy',heq.symm ▸ hp,heq.symm ▸ hd⟩).elim
  exact hh

end ErdosNesetrilDelta4.Search
