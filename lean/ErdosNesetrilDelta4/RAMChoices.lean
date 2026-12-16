module

public import ErdosNesetrilDelta4.RAMHost

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset
open scoped Classical

variable {α : Type*} {β : Type*}

def vectors [Fintype α] [LinearOrder α] (n : ℕ) : List (Fin n → α) :=
  Nat.rec (motive := fun k => List (Fin k → α)) [Fin.elim0]
    (fun _ l => ((Search.enumeration α) ×ˢ l).map fun p => Fin.cons p.1 p.2) n

lemma all_vectors [Fintype α] [LinearOrder α] {n : ℕ} (p : Fin n → α) : p ∈ vectors n := by
  induction n with
  | zero =>
    have h : p = Fin.elim0 := funext fun i => i.elim0
    exact List.mem_singleton.mpr h
  | succ n ih =>
    apply List.mem_map.mpr
    refine ⟨(p 0,fun i => p i.succ),List.mem_product.mpr ⟨?_,ih _⟩,?_⟩
    · rw [Search.enumeration,mem_sort]
      exact mem_univ _
    funext i
    cases i using Fin.cases <;> simp

lemma probe_map (l : List α) (f : α → β) (p q : β → Prop) (d : Prop) :
    probe (l.map f) p q d = probe l (fun a => p (f a)) (fun a => q (f a)) d := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (if p (f x) then q (f x) else probe (l.map f) p q d) = _
    rw [ih]
    rfl

noncomputable def firstHit [Fintype α] [LinearOrder α] {n : ℕ} (p : (Fin n → α) → Prop)
    (f : (Fin n → α) → β) (b : β) : β :=
  match Search.scan (vectors n) p with
  | some x => f x
  | none => b

lemma firstHit_cases [Fintype α] [LinearOrder α] {n : ℕ} (p : (Fin n → α) → Prop)
    (f : (Fin n → α) → β) (b : β) {P : β → Prop}
    (yes : ∀ x, p x → P (f x)) (no : (¬∃ x, p x) → P b) :
    P (firstHit p f b) := by
  unfold firstHit
  cases h : Search.scan (vectors n) p with
  | some x => exact yes x (Search.hit _ _ h)
  | none =>
    apply no
    rintro ⟨x,hx⟩
    exact Search.miss _ _ h x (all_vectors x) hx

noncomputable def Board.child [Fintype α] [LinearOrder α] (b : Board α) :=
  firstHit b.low b.peel (firstHit b.triangle b.triPeel
    (firstHit b.free b.dropOne (firstHit b.join b.add
      (firstHit b.hubs b.bridge (firstHit b.patch b.patchPeel b)))))

namespace Domain

variable {W : Input → Type*} {D : Domain W} {n : ℕ}

def Tuple (D : Domain W) (x : ∀ w, Fin n → W w) := ∀ i, D.Value (fun w => x w i)

variable [∀ w, Fintype (W w)] [∀ w, LinearOrder (W w)]

lemma Ordered.vectors (h : D.Ordered) (n : ℕ) :
    ∃ l : Listing (fun w => Fin n → W w), (∀ w, l.items w = RAM.vectors n) ∧
      ∀ x, l.good x → D.Tuple x := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ => [Fin.elim0],fun _ => True,?_⟩,fun _ => rfl,fun _ _ i => i.elim0⟩
    intro p q b hp hq hb
    exact (hp (fun _ => Fin.elim0) trivial).branch (hq _ trivial) hb
  | succ n ih =>
    obtain ⟨k,hk,g⟩ := ih
    let l := h.listing.times k
    let cons := fun w (p : W w × (Fin n → W w)) => (Fin.cons p.1 p.2 : Fin (n+1) → W w)
    let good := fun x => ∃ y, l.good y ∧ x = fun w => cons w (y w)
    refine ⟨⟨fun w => (l.items w).map (cons w),good,?_⟩,?_,?_⟩
    · intro p q b hp hq hb
      simp only [probe_map]
      exact l.run _ _ b (fun y hy => hp _ ⟨y,hy,rfl⟩) (fun y hy => hq _ ⟨y,hy,rfl⟩) hb
    · intro w
      change ((Search.enumeration (W w) ×ˢ k.items w).map (cons w)) = _
      rw [hk]
      rfl
    rintro _ ⟨y,hy,rfl⟩ i
    cases i using Fin.cases with
    | zero => simpa only [cons,Fin.cons_zero] using (show D.Value (fun w => (y w).1) from hy.1)
    | succ i => simpa only [cons,Fin.cons_succ] using g _ hy.2 i

def Recorded (D : Domain W) (b : ∀ w, Board (W w)) :=
  D.Signals (fun w => (b w).packed)

lemma Ordered.selectBoard (h : D.Ordered) {p : ∀ w, (Fin n → W w) → Prop}
    {f : ∀ w, (Fin n → W w) → Board (W w)} {b : ∀ w, Board (W w)}
    (hp : ∀ x, D.Tuple x → Test (fun w => p w (x w)))
    (hf : ∀ x, D.Tuple x → D.Recorded (fun w => f w (x w)))
    (hb : D.Recorded b) :
    D.Recorded (fun w => firstHit (p w) (f w) (b w)) := by
  obtain ⟨l,e,g⟩ := h.vectors n
  intro i x hx y hy
  refine (l.run p (fun w z => (f w z).packed i (x w) (y w)) _
    (fun _ t => hp _ (g _ t)) (fun _ t => hf _ (g _ t) _ _ hx _ hy) (hb i _ hx _ hy)).congr ?_
  intro w
  dsimp only
  rw [e,probe_scan]
  unfold firstHit
  cases Search.scan (RAM.vectors n) (p w) <;> exact Iff.rfl

end Domain
end ErdosNesetrilDelta4.RAM
