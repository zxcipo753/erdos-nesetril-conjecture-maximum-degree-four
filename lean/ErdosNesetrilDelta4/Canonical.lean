module

public import ErdosNesetrilDelta4.BoardCover

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree

open Finset

def bits (a b c d e f : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
    (if d then 8 else 0) + (if e then 16 else 0) + (if f then 32 else 0)

lemma bit_fields : ∀ a b c d e f : Bool,
    let n := bits a b c d e f
    n < 64 ∧ (n / 1 % 2 = 1 ↔ a = true) ∧ (n / 2 % 2 = 1 ↔ b = true) ∧
    (n / 4 % 2 = 1 ↔ c = true) ∧ (n / 8 % 2 = 1 ↔ d = true) ∧
    (n / 16 % 2 = 1 ↔ e = true) ∧ (n / 32 % 2 = 1 ↔ f = true) := by decide +kernel

def flags (D : Finset Kind) : ℕ :=
  bits (decide ({0,1} ∈ D)) (decide ({0,2} ∈ D)) (decide ({0,3} ∈ D))
    (decide ({1,2} ∈ D)) (decide ({1,3} ∈ D)) (decide ({2,3} ∈ D))

def position (S : Kind) : ℕ :=
  if S = {0,1} then 1 else if S = {0,2} then 2 else if S = {0,3} then 4
    else if S = {1,2} then 8 else if S = {1,3} then 16 else 32

def masks (n : ℕ) : Finset Kind :=
  pairs.toFinset.filter fun S => n / position S % 2 = 1

lemma small_flags (D : Finset Kind) : flags D < 64 := by
  exact (bit_fields _ _ _ _ _ _).1

lemma flags_inverse (D : Finset Kind) (hs : D ⊆ pairs.toFinset) :
    masks (flags D) = D := by
  ext S
  rw [masks,mem_filter]
  by_cases hm : S ∈ pairs.toFinset
  · rw [and_iff_right hm]
    simp only [List.mem_toFinset,pairs,List.mem_cons,List.not_mem_nil,or_false] at hm
    have g := bit_fields (decide ({0,1} ∈ D)) (decide ({0,2} ∈ D)) (decide ({0,3} ∈ D))
      (decide ({1,2} ∈ D)) (decide ({1,3} ∈ D)) (decide ({2,3} ∈ D))
    simp only [decide_eq_true_eq] at g
    obtain ⟨_,a,b,c,d,e,f⟩ := g
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show position {0,1} = 1 by decide]; exact a
    · rw [show position {0,2} = 2 by decide]; exact b
    · rw [show position {0,3} = 4 by decide]; exact c
    · rw [show position {1,2} = 8 by decide]; exact d
    · rw [show position {1,3} = 16 by decide]; exact e
    · rw [show position {2,3} = 32 by decide]; exact f
  exact iff_of_false (fun h => hm h.1) (fun h => hm (hs h))

def exchange (D : Finset Kind) (a b : Row) :=
  D.image fun S => S.image (Equiv.swap a b)

def Reduced (r : ℕ) (D : Finset Kind) : Prop :=
  ∀ a b : Row, (a.val < r ↔ b.val < r) → flags D ≤ flags (exchange D a b)

instance (r : ℕ) (D : Finset Kind) : Decidable (Reduced r D) := by
  unfold Reduced
  infer_instance

variable {V : Type*} [DecidableEq V] [Fintype V] {r : ℕ}

namespace Root

variable (p : Root V r)

def swap (a b : Row) (hk : a.val < r ↔ b.val < r) : Root V r where
  M := p.M
  v := p.v
  t := p.t ∘ Equiv.swap a b
  mono := p.mono.comp (Equiv.swap a b).injective
  onto := by
    intro x
    rw [p.onto]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨Equiv.swap a b i,by simp⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  marked := by
    intro i
    rw [Function.comp_apply,p.marked]
    by_cases h : i = a
    · rw [h,Equiv.swap_apply_left]; exact hk.symm
    by_cases k : i = b
    · rw [k,Equiv.swap_apply_right]; exact hk
    rw [Equiv.swap_apply_of_ne_of_ne h k]
  full := fun i => p.full _
  low := p.low
  high := p.high

lemma moved (a b : Row) (hk : a.val < r ↔ b.val < r) :
    (p.swap a b hk).data.doubles = exchange p.data.doubles a b := by
  let q := p.swap a b hk
  let e := Equiv.swap a b
  have hx (x : V) : q.mask x = (p.mask x).image e := by
    ext i
    rw [q.has,mem_image]
    change x ∈ p.M.A (p.t (e i)) ↔ _
    constructor
    · exact fun h => ⟨e i,(p.has _ _).mpr h,by simp [e]⟩
    rintro ⟨j,hj,rfl⟩
    rw [show e (e j) = j by simp [e]]
    exact (p.has _ _).mp hj
  ext S
  rw [exchange,mem_image,q.double_iff]
  constructor
  · rintro ⟨hs,x,hx'⟩
    obtain ⟨ho,rfl⟩ := q.group_mem.mp hx'
    rw [hx,card_image_of_injective _ e.injective] at hs
    exact ⟨p.mask x,(p.double_iff _).mpr ⟨hs,x,p.group_mem.mpr ⟨ho,rfl⟩⟩,(hx x).symm⟩
  rintro ⟨T,ht,rfl⟩
  obtain ⟨hc,x,hx'⟩ := (p.double_iff _).mp ht
  obtain ⟨ho,he⟩ := p.group_mem.mp hx'
  exact ⟨(card_image_of_injective _ e.injective).trans hc,x,
    q.group_mem.mpr ⟨ho,(hx x).trans (congrArg (fun s : Kind => s.image e) he)⟩⟩

include p in
theorem minimal : ∃ q : Root V r, Reduced r q.data.doubles := by
  classical
  let P := fun n => ∃ q : Root V r, flags q.data.doubles = n
  have h : ∃ n, P n := ⟨_,p,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec h
  refine ⟨q,fun a b hk => ?_⟩
  rw [hq]
  exact Nat.find_min' h ⟨q.swap a b hk, congrArg flags (q.moved a b hk)⟩

end Root
end ErdosNesetrilDelta4.Appendix.Tree
