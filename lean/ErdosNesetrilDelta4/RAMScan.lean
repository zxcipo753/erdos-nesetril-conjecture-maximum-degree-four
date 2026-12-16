module

public import ErdosNesetrilDelta4.RAMGroups

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset
open scoped Classical

lemma Test.branch {p q r : Input → Prop} (h : Test p) (g : Test q) (f : Test r)
    [DecidablePred p] : Test (fun w => if p w then q w else r w) :=
  ((h.both g).either (h.neg.both f)).congr fun w => by
    by_cases e : p w <;> simp [e]

variable {α : Type*} {β : Type*}

/-- Observe the first successful candidate. An empty scan evaluates the
continuation. This permits products of lists without storing the product. -/
noncomputable def probe (l : List α) (p q : α → Prop) (b : Prop) : Prop :=
  l.foldr (fun x r => if p x then q x else r) b

lemma probe_scan (l : List α) (p q : α → Prop) [DecidablePred p] (b : Prop) :
    probe l p q b = (match Search.scan l p with | some z => q z | none => b) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : p x
    · simp [probe,Search.scan,h]
    simpa only [probe,Search.scan,List.foldr_cons,ite_eq_right h] using ih

lemma probe_exists (l : List α) (p : α → Prop) :
    probe l p (fun _ => True) False ↔ ∃ x ∈ l, p x := by
  induction l with
  | nil => simp [probe]
  | cons x l ih =>
    change (if p x then True else probe l p (fun _ => True) False) ↔ _
    by_cases h : p x <;> simp [h,ih]

lemma probe_cont (l : List α) (p q : α → Prop) (b : Prop) :
    probe l p q b = if ∃ x ∈ l, p x then probe l p q False else b := by
  induction l with
  | nil => simp [probe]
  | cons x l ih =>
    change (if p x then q x else probe l p q b) =
      if ∃ y ∈ x :: l, p y then (if p x then q x else probe l p q False) else b
    by_cases h : p x <;> simp [h,ih]

lemma probe_product (l : List α) (k : List β) (p q : α × β → Prop) (b : Prop) :
    probe (l ×ˢ k) p q b =
      probe l (fun x => ∃ y ∈ k, p (x,y))
        (fun x => probe k (fun y => p (x,y)) (fun y => q (x,y)) False) b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.product_cons]
    have eq : probe ((k.map (Prod.mk x)) ++ (l ×ˢ k)) p q b =
        probe k (fun y => p (x,y)) (fun y => q (x,y)) (probe (l ×ˢ k) p q b) := by
      simp only [probe,List.foldr_append,List.foldr_map]
    rw [eq,probe_cont k,ih]
    simp only [probe,List.foldr_cons]
    split_ifs <;> rfl

lemma probe_ordered [LinearOrder α] (l : List α) (p q : α → Prop) (b : Prop)
    (hs : l.Pairwise (· ≤ ·)) :
    probe l p q b ↔
      (∃ x ∈ l, p x ∧ q x ∧ ∀ y ∈ l, p y → x ≤ y) ∨ ((∀ y ∈ l, ¬p y) ∧ b) := by
  induction l with
  | nil => simp [probe]
  | cons x l ih =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp hs
    change (if p x then q x else probe l p q b) ↔ _
    by_cases hx : p x
    · rw [ite_eq_left hx]
      constructor
      · intro h
        refine .inl ⟨x,List.mem_cons_self,hx,h,?_⟩
        intro y hy _
        rcases List.mem_cons.mp hy with rfl|hy
        · exact le_rfl
        exact lo y hy
      rintro (⟨y,hy,_,hq,hm⟩|⟨hn,_⟩)
      · rcases List.mem_cons.mp hy with rfl|hy
        · exact hq
        exact (le_antisymm (hm _ List.mem_cons_self hx) (lo y hy)) ▸ hq
      exact (hn _ List.mem_cons_self hx).elim
    rw [ite_eq_right hx,ih tail]
    simp [hx]

structure Listing (W : Input → Type*) where
  items : ∀ w, List (W w)
  good : (∀ w, W w) → Prop
  run : ∀ (p q : ∀ w, W w → Prop) (b : Input → Prop),
    (∀ x, good x → Test (fun w => p w (x w))) →
    (∀ x, good x → Test (fun w => q w (x w))) → Test b →
    Test (fun w => probe (items w) (p w) (q w) (b w))

variable {W : Input → Type*} {Y : Input → Type*}

lemma Listing.existsQ (L : Listing W) (p : ∀ w, W w → Prop)
    (h : ∀ x, L.good x → Test (fun w => p w (x w))) :
    Test (fun w => ∃ x ∈ L.items w, p w x) :=
  (L.run p (fun _ _ => True) (fun _ => False) h (fun _ _ => Test.constant True)
    (Test.constant False)).congr fun _ => probe_exists _ _

def Listing.times (L : Listing W) (K : Listing Y) : Listing (fun w => W w × Y w) where
  items w := L.items w ×ˢ K.items w
  good x := L.good (fun w => (x w).1) ∧ K.good (fun w => (x w).2)
  run := by
    intro p q b hp hq hb
    simp only [probe_product]
    apply L.run
    · intro x hx
      exact K.existsQ (fun w y => p w (x w,y))
        (fun y hy => hp (fun w => (x w,y w)) ⟨hx,hy⟩)
    · intro x hx
      exact K.run (fun w y => p w (x w,y)) (fun w y => q w (x w,y)) (fun _ => False)
        (fun y hy => hp (fun w => (x w,y w)) ⟨hx,hy⟩)
        (fun y hy => hq (fun w => (x w,y w)) ⟨hx,hy⟩) (Test.constant False)
    exact hb

def Listing.fixed (l : List α) : Listing (fun _ => α) where
  items _ := l
  good x := ∃ i, x = fun _ => i
  run := by
    intro p q b hp hq hb
    induction l with
    | nil => exact hb
    | cons i l ih =>
      exact (hp _ ⟨i,rfl⟩).branch (hq _ ⟨i,rfl⟩) ih

variable [∀ w, LinearOrder (W w)] [∀ w, Fintype (W w)] {D : Domain W}

def Domain.Ordered.listing (h : D.Ordered) : Listing W where
  items w := Search.enumeration (W w)
  good := D.Value
  run := by
    intro p q b hp hq hb
    have yes : Test (fun w => ∃ x, p w x ∧ q w x ∧ ∀ y, p w y → x ≤ y) := by
      apply D.existsQ
      intro x hx
      refine (hp _ hx).both ((hq _ hx).both ?_)
      apply D.allQ
      intro y hy
      exact (hp _ hy).imp ((Easy.le hx hy).congr fun w => (h w _ _).symm)
    refine (yes.either ((D.existsQ hp).neg.both hb)).congr ?_
    intro w
    unfold Search.enumeration
    rw [probe_ordered _ _ _ _ (Finset.pairwise_sort _ _)]
    simp

lemma Domain.Ordered.ticketProbe (h : D.Ordered)
    {p q : ∀ w, Search.Ticket (W w) 10 → Prop} {b : Input → Prop}
    (hp : D.TicketQ p) (hq : D.TicketQ q) (hb : Test b) :
    Test (fun w => probe (Search.tickets (W w) 10) (p w) (q w) (b w)) := by
  let v := h.listing
  let g := Listing.fixed (Search.enumeration (Fin 10))
  let l := v.times (g.times (v.times (g.times v)))
  have liftP (r : ∀ w, Search.Ticket (W w) 10 → Prop) (hr : D.TicketQ r)
      (x : ∀ w, Search.Ticket (W w) 10) (hx : l.good x) :
      Test (fun w => r w (x w)) := by
    obtain ⟨ha,⟨i,hi⟩,hc,⟨j,hj⟩,he⟩ := hx
    change D.Value _ at ha hc he
    refine (hr _ ha i _ hc j _ he).congr ?_
    intro w
    rw [← congrFun hi w,← congrFun hj w]
  exact l.run p q b (liftP p hp) (liftP q hq) hb

end ErdosNesetrilDelta4.RAM
