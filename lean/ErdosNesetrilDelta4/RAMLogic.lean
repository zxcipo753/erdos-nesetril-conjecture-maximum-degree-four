module

public import ErdosNesetrilDelta4.RAMIteration

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset
open scoped Classical

noncomputable def bit (P : Prop) : ℕ := if P then 1 else 0
def Test (P : Input → Prop) := Easy (fun w => bit (P w))

variable {P Q : Input → Prop} {f g a : Input → ℕ}

lemma Test.congr (h : Test P) (e : ∀ w, P w ↔ Q w) : Test Q :=
  (show P = Q from funext fun w => propext (e w)) ▸ h

lemma Test.choose (h : Test P) (hf : Easy f) (hg : Easy g) [DecidablePred P] :
    Easy (fun w => if P w then f w else g w) := by
  refine (Easy.select h hg hf).congr ?_
  intro w
  by_cases hw : P w <;> simp [bit,hw]

lemma Easy.isZero (hf : Easy f) : Test (fun w => f w = 0) := by
  refine (hf.select (.const 1) (.const 0)).congr ?_
  intro w
  by_cases h : f w = 0 <;> simp [bit,h]

lemma Easy.le (hf : Easy f) (hg : Easy g) : Test (fun w => f w ≤ g w) :=
  (hf.sub hg).isZero.congr fun _ => Nat.sub_eq_zero_iff_le

lemma Test.neg (h : Test P) : Test (fun w => ¬ P w) := by
  refine (Easy.isZero h).congr ?_
  intro w
  by_cases hw : P w <;> simp [bit,hw]

lemma Test.both (h : Test P) (g : Test Q) : Test (fun w => P w ∧ Q w) := by
  refine (h.choose g (Easy.const 0)).congr ?_
  intro w
  by_cases hp : P w <;> simp [bit,hp]

lemma Test.either (h : Test P) (g : Test Q) : Test (fun w => P w ∨ Q w) :=
  (h.neg.both g.neg).neg.congr fun _ => by tauto

lemma Test.imp (h : Test P) (g : Test Q) : Test (fun w => P w → Q w) :=
  (h.neg.either g).congr fun _ => by tauto

lemma Test.iff (h : Test P) (g : Test Q) : Test (fun w => P w ↔ Q w) :=
  ((h.imp g).both (g.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

lemma Easy.lt (hf : Easy f) (hg : Easy g) : Test (fun w => f w < g w) :=
  (hg.le hf).neg.congr fun _ => not_le

lemma Easy.eq (hf : Easy f) (hg : Easy g) : Test (fun w => f w = g w) :=
  ((hf.le hg).both (hg.le hf)).congr fun _ => le_antisymm_iff.symm

lemma Easy.min (hf : Easy f) (hg : Easy g) : Easy (fun w => min (f w) (g w)) :=
  ((hf.le hg).choose hf hg).congr fun _ => (min_def _ _).symm

lemma Easy.max (hf : Easy f) (hg : Easy g) : Easy (fun w => max (f w) (g w)) :=
  ((hf.le hg).choose hg hf).congr fun _ => (max_def _ _).symm

lemma Easy.pow (hf : Easy f) (k : ℕ) : Easy (fun w => f w ^ k) := by
  induction k with
  | zero => exact (const 1).congr fun _ => (pow_zero _).symm
  | succ k ih => exact (ih.mul hf).congr fun _ => (pow_succ _ _).symm

lemma Reads.get {F : Input → Vector} (h : Reads F) (hi : Easy f)
    (out : ∀ w i, w.N ≤ i → F w i = 0) : Easy (fun w => F w (f w)) := by
  have hj := h _ hi.index fun w => by
    have := w.pos
    split <;> omega
  refine ((hi.lt Easy.inputSize).choose hj (.const 0)).congr ?_
  intro w
  by_cases hp : f w < w.N
  · simp only [ite_eq_left hp]
  rw [ite_eq_right hp,out w _ (le_of_not_gt hp)]

/-- Clock and accumulator use the first two cells. No bound on sums for
unreachable states is needed. -/
theorem Easy.sum {F : Input → Vector} (ha : Easy a)
    (hF : ∀ i, Easy i → Easy (fun w => F w (i w)))
    (ha' : ∀ w, a w ≤ w.N) (hs : ∀ w, (∑ i ∈ range (a w), F w i) ≤ w.N) :
    Easy (fun w => ∑ i ∈ range (a w), F w i) := by
  let V := fun (w : Input) (j i : ℕ) =>
    if i = 0 then j else if i = 1 then ∑ l ∈ range j, F w l else 0
  let G := fun (w : Input) (v : Vector) (i : ℕ) =>
    if i = 0 then v 0 + 1 else if i = 1 then v 1 + F w (v 0) else 0
  have init : Reads (fun w => V w 0) := by
    intro i _ _
    exact (const 0).congr fun w => by simp [V]
  have stepV (y : Input → Vector) (hy : Reads y) : Reads (fun w => G w (y w)) := by
    intro i hi _
    have c := hy _ (const 0) fun w => w.pos
    have t := hy _ (const 1) fun w => w.two
    exact (hi.eq (const 0)).choose (c.add (const 1))
      ((hi.eq (const 1)).choose (t.add (hF _ c)) (const 0))
  have recV (w : Input) (j : ℕ) : V w (j+1) = G w (V w j) := by
    funext i
    simp [V,G,sum_range_succ]
  have bound (w : Input) (j : ℕ) (hj : j ≤ a w) (i : ℕ) (_ : i < w.N) :
      V w j i ≤ w.N := by
    have hu : (∑ l ∈ range j, F w l) ≤ w.N :=
      (sum_le_sum_of_subset (range_mono hj)).trans (hs w)
    have := ha' w
    unfold V
    split <;> first | omega | split <;> omega
  have out (w : Input) (j i : ℕ) (h : w.N ≤ i) : V w j i = 0 := by
    have := w.two
    simp only [V,ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : i ≠ 1)]
  have h := Reads.iteration ha init stepV recV bound out
  exact (h _ (const 1) (fun w => w.two)).congr fun _ => by simp [V]

lemma Easy.count {P : Input → ℕ → Prop} [∀ w, DecidablePred (P w)]
    (ha : Easy a) (ha' : ∀ w, a w ≤ w.N)
    (hp : ∀ i, Easy i → Test (fun w => P w (i w))) :
    Easy (fun w => ((range (a w)).filter (P w)).card) := by
  have eq (w : Input) : (∑ i ∈ range (a w), bit (P w i)) = ((range (a w)).filter (P w)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : P w i <;> simp [bit, h]
  apply Easy.congr (f := fun w => ∑ i ∈ range (a w), bit (P w i)) _ eq
  exact ha.sum (F := fun w i => bit (P w i)) (fun i h => hp i h) ha'
    fun w => by rw [eq]; exact (card_filter_le _ _).trans (by rw [card_range]; exact ha' w)

lemma Test.existsLt {P : Input → ℕ → Prop} (ha : Easy a) (ha' : ∀ w, a w ≤ w.N)
    (hp : ∀ i, Easy i → Test (fun w => P w (i w))) :
    Test (fun w => ∃ i < a w, P w i) := by
  have h := Easy.count (P := P) ha ha' hp
  apply ((Easy.const 0).lt h).congr
  intro w
  simp only [card_pos,Finset.Nonempty,mem_filter,mem_range]

lemma Test.forallLt {P : Input → ℕ → Prop} (ha : Easy a) (ha' : ∀ w, a w ≤ w.N)
    (hp : ∀ i, Easy i → Test (fun w => P w (i w))) :
    Test (fun w => ∀ i < a w, P w i) := by
  refine (Test.existsLt (P := fun w i => ¬P w i) ha ha' (fun i hi => (hp i hi).neg)).neg.congr ?_
  intro w
  simp only [not_exists,not_and,not_not]

end ErdosNesetrilDelta4.RAM
