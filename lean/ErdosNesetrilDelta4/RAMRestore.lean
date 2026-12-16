module

public import ErdosNesetrilDelta4.RAMLocal

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset Board
open scoped Classical

variable {W : Input → Type*} {D : Domain W} {b c : ∀ w, Board (W w)}
  {v : ∀ w, Ink (W w)} [∀ w, Fintype (W w)]

lemma Recorded.good (r : D.Room) (h : D.Recorded b) (g : r.grid.Paints v) :
    Test (fun w => (b w).Good (v w)) := by
  have a : Test (fun w => ∀ x y, x ∈ (b w).sites → y ∈ (b w).sites →
      (b w).conflict.Adj x y → v w x ≠ v w y) := by
    apply r.grid.allQ
    intro x hx
    apply r.grid.allQ
    intro y hy
    have eq := (g _ hx).inspect (p := fun w i => v w (y w) = i) (g _ hy)
    exact (h.sites r _ hx).imp ((h.sites r _ hy).imp ((h.conflict r _ hx _ hy).imp
      (eq.neg.congr fun _ => ne_comm)))
  exact a.congr fun _ => ⟨fun f _ hx _ hy => f _ _ hx hy,fun f _ _ hx hy => f hx hy⟩

variable [∀ w, LinearOrder (W w)]

lemma Recorded.trial (r : D.Room) (h : D.Recorded b) (k : D.Recorded c)
    (g : r.grid.Paints v) (p : Trial) :
    r.grid.Paints (fun w => applyTrial (r.grid.key w) (b w) (c w) (v w) p) := by
  intro x hx
  have u : r.grid.SetOf (fun w => (b w).sites \ (c w).sites) :=
    fun _ y => ((h.sites r _ y).both (k.sites r _ y).neg).congr fun _ => mem_sdiff.symm
  have o : Easy (fun w => offset (r.grid.key w) ((b w).sites \ (c w).sites) (x w)) := by
    unfold offset
    apply r.grid.card
    apply u.filter
    exact fun _ y => Easy.lt y hx
  have a : Fixed (fun w => label (r.grid.key w) ((b w).sites \ (c w).sites) (x w)) :=
    Fixed.fin ((Easy.const 15).min o)
  exact Fixed.choose (k.sites r _ hx) (g _ hx) (a.map p)

lemma Recorded.restore (r : D.Room) (h : D.Recorded b) (k : D.Recorded c)
    (g : r.grid.Paints v) :
    r.grid.Paints (fun w => Board.restore (r.grid.key w) (b w) (c w) (v w)) := by
  intro x hx i
  have hh := (Listing.fixed trials).run
    (fun w p => (b w).Good (applyTrial (r.grid.key w) (b w) (c w) (v w) p))
    (fun w p => applyTrial (r.grid.key w) (b w) (c w) (v w) p (x w) = i)
    (fun w => v w (x w) = i)
    (by rintro _ ⟨p,rfl⟩; exact h.good r (h.trial r k g p))
    (by rintro _ ⟨p,rfl⟩; exact h.trial r k g p _ hx i) (g _ hx i)
  apply hh.congr
  intro w
  dsimp only [Listing.fixed, Board.restore]
  generalize trials = l
  rw [probe_scan]
  cases Search.scan l (fun p => (b w).Good (applyTrial (r.grid.key w) (b w) (c w) (v w) p)) <;> exact Iff.rfl

end ErdosNesetrilDelta4.RAM.Domain
