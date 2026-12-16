module

public import ErdosNesetrilDelta4.RAMBridge

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Board

open Finset SimpleGraph Construct Domain
open scoped Classical

universe v u
variable {α : Type v} [Fintype α] [LinearOrder α] {V : Type u}
  [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset G.edgeSet} {f : V ↪ α} {b : Board α}

omit [Fintype α] in
lemma Represents.active_now (h : b.Represents f G U)
    (l : ¬∃ q, b.low q) (t : ¬∃ q, b.triangle q) (g : ¬∃ q, b.free q) :
    Active G U := by
  apply now_active
  · rintro ⟨e,he,k⟩
    obtain ⟨x,y,a,rfl⟩ := site_cases e
    exact l ⟨![f x,f y],(h.active _).mpr he,(h.count he).trans_lt k⟩
  · rintro ⟨p,_,a,c,s⟩
    exact t ⟨f ∘ p,(h.has _ _).mpr s,(h.edge _ _).mpr a,(h.edge _ _).mpr c⟩
  rintro ⟨x,hx⟩
  exact g ⟨![f x],(h.free_iff _).mpr hx⟩

/-- The recursive hypothesis is polymorphic in the surviving host type,
just as in Construct.advance. All boards use the original label array. -/
def Descends.{a,b} (α : Type a) [Fintype α] [LinearOrder α] (N n : ℕ) : Prop :=
  ∀ {V : Type b} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset G.edgeSet} {f : V ↪ α} {b : Board α}, b.Represents f G U →
      (∀ z, G.degree z ≤ 4) → Fintype.card V ≤ N → level N G U < n → Trace b n

lemma Represents.advanceOne {N n : ℕ} (ih : Descends.{v,u} α N n)
    (h : b.Represents f G U) (hd : ∀ z, G.degree z ≤ 4)
    (hn : Fintype.card V ≤ N) (lt : level N G U < n+1) : Trace b (n+1) := by
  let P := fun c => b.child = c → Trace b (n+1)
  have smaller {c : Board α} (ext : b.Extends c) (hc : Trace c n) : P c := by
    intro eq
    subst c
    exact hc.step ext
  have peelOK {c : Board α} (p : Shorter b c f G U) : P c := by
    obtain ⟨R,sub,k⟩ := p.down
    have a := level_peel sub N
    exact smaller p.back (ih k hd hn (by omega))
  have all : P b.child := by
    rw [Board.child]
    apply firstHit_cases
    · exact fun _ t => peelOK (h.peel t)
    intro low
    apply firstHit_cases
    · exact fun _ t => peelOK (h.triangle hd t)
    intro tri
    apply firstHit_cases
    · intro q t
      obtain ⟨s,hs,k,e⟩ := h.drop t
      have sz : Fintype.card (s : Set V) < Fintype.card V := by simpa using hs
      have a := level_drop hn _ (induced_four hd s) (Or.inl sz) U
      exact smaller e (ih k (induced_four hd s) (sz.le.trans hn) (by omega))
    intro free
    apply firstHit_cases
    · intro q t
      obtain ⟨x,y,ne,missing,l,r,k,e⟩ := h.link t
      have hf := addLink_bound ne hd l r
      have a := level_drop hn _ hf (Or.inr ⟨rfl,more ne missing⟩) U
      exact smaller e (ih k hf hn (by omega))
    intro join
    have act := h.active_now low tri free
    have reg := regular hd act (by
      rintro ⟨q,t⟩
      exact join ⟨_,(h.join_iff q).mpr t⟩)
    apply firstHit_cases
    · intro q t
      obtain ⟨p,k,e⟩ := h.bridge reg act t
      have sz : Fintype.card (p.outside : Set V) < Fintype.card V := by
        simpa using p.outside_small
      have a := level_drop hn p.bridge p.bridge_bound (Or.inl sz) U
      exact smaller e (ih k p.bridge_bound (sz.le.trans hn) (by omega))
    intro hubs
    apply firstHit_cases
    · exact fun _ t => peelOK (h.patch hd t)
    intro patch
    have no : NoHubs G := no_hubs (by
      rintro ⟨q,t⟩
      exact hubs ⟨_,(h.eligible q).mpr t⟩)
    have np := no_patch act reg no (by
      rintro ⟨q,t⟩
      exact patch ⟨_,(h.patchTest q).mpr t⟩)
    exact fun eq => Trace.stop (h.terminal reg act no np) eq _
  exact all rfl

theorem descends (α : Type v) [Fintype α] [LinearOrder α] (N n : ℕ) :
    Descends.{v,u} α N n := by
  induction n with
  | zero =>
    intro V _ _ G _ U f b h hd hn lt
    exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro V _ _ G _ U f b h hd hn lt
    exact Represents.advanceOne ih h hd hn lt

theorem Represents.trace {N : ℕ} (h : b.Represents f G U) (hd : ∀ z, G.degree z ≤ 4)
    (hn : Fintype.card V ≤ N) : Trace b ((2*N+1)^3) :=
  descends α N _ h hd hn (depth hd hn U)

end ErdosNesetrilDelta4.RAM.Board
