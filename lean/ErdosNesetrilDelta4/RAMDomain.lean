module

public import ErdosNesetrilDelta4.RAMLogic
public import ErdosNesetrilDelta4.Insertion

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset
open scoped Classical

lemma Test.constant (P : Prop) : Test (fun _ => P) := Easy.const (bit P)

lemma Test.anyFixed {ι : Type*} [Fintype ι] {P : Input → ι → Prop}
    (h : ∀ i, Test (fun w => P w i)) : Test (fun w => ∃ i, P w i) := by
  have aux (s : Finset ι) : Test (fun w => ∃ i ∈ s, P w i) := by
    induction s using Finset.induction_on with
    | empty => exact (constant False).congr fun _ => by simp
    | @insert i s _ ih => exact ((h i).either ih).congr fun _ => by simp
  exact (aux univ).congr fun _ => by simp

lemma Test.allFixed {ι : Type*} [Fintype ι] {P : Input → ι → Prop}
    (h : ∀ i, Test (fun w => P w i)) : Test (fun w => ∀ i, P w i) :=
  (Test.anyFixed (P := fun w i => ¬ P w i) (fun i => (h i).neg)).neg.congr fun _ => by simp

lemma Easy.fixedSum {ι : Type*} [Fintype ι] {F : Input → ι → ℕ}
    (h : ∀ i, Easy (fun w => F w i)) : Easy (fun w => ∑ i, F w i) := by
  have aux (s : Finset ι) : Easy (fun w => ∑ i ∈ s, F w i) := by
    induction s using Finset.induction_on with
    | empty => exact (const 0).congr fun _ => by simp
    | @insert i s hi ih => exact ((h i).add ih).congr fun _ => (sum_insert hi).symm
  exact aux univ

lemma Easy.lookup {F : Input → Vector} (h : Reads F) {i : Input → ℕ} (hi : Easy i) :
    Easy (fun w => if i w < w.N then F w (i w) else 0) := by
  have e := h _ hi.index (fun w => by have := w.pos; split <;> omega)
  refine ((hi.lt inputSize).choose e (.const 0)).congr ?_
  intro w
  split <;> simp_all only

/-- A finite, nonempty family with a computable enumeration. The upper
bound is on the size of the whole enumeration, including unused entries. -/
structure Domain (W : Input → Type*) where
  width : Input → ℕ
  pos : ∀ w, 0 < width w
  size : Easy width
  bound : ∀ w, width w ≤ w.N
  key : ∀ w, W w → ℕ
  get : ∀ w, ℕ → W w
  lt : ∀ w (x : W w), key w x < width w
  roundtrip : ∀ w (x : W w), get w (key w x) = x
  index : ∀ w i, i < width w → key w (get w i) = i

namespace Domain

variable {W : Input → Type*} (D : Domain W)

def Value (x : ∀ w, W w) := Easy (fun w => D.key w (x w))

def Query (P : ∀ w, W w → Prop) :=
  ∀ x, D.Value x → Test (fun w => P w (x w))

def SetOf (S : ∀ w, Finset (W w)) := D.Query (fun w x => x ∈ S w)

def Binary (P : ∀ w, W w → W w → Prop) :=
  ∀ x, D.Value x → D.Query (fun w => P w (x w))

lemma injective (w : Input) : Function.Injective (D.key w) :=
  Function.LeftInverse.injective (D.roundtrip w)

lemma read {i : Input → ℕ} (hi : Easy i) (ht : ∀ w, i w < D.width w) :
    D.Value (fun w => D.get w (i w)) := hi.congr fun w => (D.index _ _ (ht w)).symm

def safe (i : Input → ℕ) (w : Input) :=
  D.get w (if i w < D.width w then i w else 0)

lemma safe_ok {i : Input → ℕ} (hi : Easy i) : D.Value (D.safe i) :=
  D.read ((hi.lt D.size).choose hi (.const 0)) fun w => by
    have := D.pos w
    split <;> omega

lemma existsQ {P : ∀ w, W w → Prop} (h : D.Query P) : Test (fun w => ∃ x, P w x) := by
  have he := Test.existsLt (P := fun w i => P w (D.get w (if i < D.width w then i else 0)))
    D.size D.bound (fun _ hi => h _ (D.safe_ok hi))
  refine he.congr ?_
  intro w
  constructor
  · rintro ⟨i,_,h'⟩
    exact ⟨_,h'⟩
  rintro ⟨x,hx⟩
  exact ⟨_,D.lt w x,by rwa [ite_eq_left (D.lt w x),D.roundtrip]⟩

lemma allQ {P : ∀ w, W w → Prop} (h : D.Query P) : Test (fun w => ∀ x, P w x) :=
  (D.existsQ (P := fun w x => ¬P w x) (fun _ hi => (h _ hi).neg)).neg.congr fun _ => by simp

lemma eq {x y : ∀ w, W w} (hx : D.Value x) (hy : D.Value y) : Test (fun w => x w = y w) :=
  (Easy.eq hx hy).congr fun w => (D.injective w).eq_iff

lemma pick {P : Input → Prop} [DecidablePred P] (h : Test P)
    {x y : ∀ w, W w} (hx : D.Value x) (hy : D.Value y) :
    D.Value (fun w => if P w then x w else y w) :=
  (h.choose hx hy).congr fun _ => by dsimp only; split <;> rfl

lemma card {S : ∀ w, Finset (W w)} (h : D.SetOf S) :
    Easy (fun w => (S w).card) := by
  let P := fun w i => D.get w (if i < D.width w then i else 0) ∈ S w
  refine (Easy.count (P := P) D.size D.bound (fun _ hi => h _ (D.safe_ok hi))).congr ?_
  intro w
  apply card_bij (fun i _ => D.get w i)
  · intro i hi
    obtain ⟨hr,hm⟩ := mem_filter.mp hi
    simpa only [P,ite_eq_left (mem_range.mp hr)] using hm
  · intro i hi j hj he
    exact (D.index w i (mem_range.mp (mem_filter.mp hi).1)).symm.trans
      ((congrArg (D.key w) he).trans (D.index w j (mem_range.mp (mem_filter.mp hj).1)))
  intro x hx
  refine ⟨_,mem_filter.mpr ⟨mem_range.mpr (D.lt w x),?_⟩,D.roundtrip w x⟩
  unfold P
  rwa [ite_eq_left (D.lt w x),D.roundtrip]

lemma card_le (w : Input) (s : Finset (W w)) : s.card ≤ D.width w := by
  rw [← card_range (D.width w)]
  exact card_le_card_of_injOn (D.key w) (fun x _ => mem_range.mpr (D.lt w x))
    (D.injective w).injOn

lemma sum [∀ w, Fintype (W w)] {F : ∀ w, W w → ℕ}
    (h : ∀ x, D.Value x → Easy (fun w => F w (x w)))
    (hb : ∀ w, (∑ x, F w x) ≤ w.N) : Easy (fun w => ∑ x, F w x) := by
  let g := fun w i => F w (D.get w (if i < D.width w then i else 0))
  have eq (w : Input) : (∑ i ∈ range (D.width w), g w i) = ∑ x, F w x := by
    apply sum_bij (fun i _ => D.get w i)
    · exact fun _ _ => mem_univ _
    · intro i hi j hj he
      exact (D.index w i (mem_range.mp hi)).symm.trans
        ((congrArg (D.key w) he).trans (D.index w j (mem_range.mp hj)))
    · exact fun x _ => ⟨_,mem_range.mpr (D.lt w x),D.roundtrip w x⟩
    intro i hi
    simp only [g,ite_eq_left (mem_range.mp hi)]
  exact (Easy.sum (F := g) D.size (fun i hi => h _ (D.safe_ok hi)) D.bound
    (fun w => (eq w).trans_le (hb w))).congr eq

lemma key_of_unique [∀ w, Fintype (W w)] {x : ∀ w, W w}
    (h : D.Query (fun w i => i = x w)) : D.Value x := by
  let g := fun (w : Input) i => if i = x w then D.key w i else 0
  have eq (w : Input) : (∑ i, g w i) = D.key w (x w) := by simp [g]
  exact (D.sum (F := g) (fun i hi => (h _ hi).choose hi (.const 0))
    (fun w => (eq w).trans_le ((D.lt w _).le.trans (D.bound w)))).congr eq

end Domain
end ErdosNesetrilDelta4.RAM
