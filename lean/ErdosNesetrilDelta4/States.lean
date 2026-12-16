module

public import ErdosNesetrilDelta4.OddCycle
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

abbrev Groups (W : Type*) (t : ℕ) := Fin t → Finset W

variable {W : Type*} {t : ℕ} {D : SimpleGraph W} {U : Finset W} {x y : W}
  {B : Groups W t} {i j : Fin t}

structure State (D : SimpleGraph W) (U : Finset W) (x : W) (B : Groups W t) : Prop where
  hole : x ∈ U
  free : ∀ i, x ∉ B i
  cover : ∀ z, z ∈ U ↔ z = x ∨ ∃ i, z ∈ B i
  unique : ∀ ⦃z i j⦄, z ∈ B i → z ∈ B j → i = j
  bi : ∀ i, BipartiteOn D (B i)

noncomputable def total (g : Finset W → ℕ) (B : Groups W t) : ℕ := ∑ i, g (B i)

noncomputable def potential (D : SimpleGraph W) (B : Groups W t) : ℕ × ℕ :=
  (total (firstCost D) B, total (edgesIn D) B)

structure Optimal (D : SimpleGraph W) (U : Finset W) (x : W) (B : Groups W t) : Prop
    extends State D U x B where
  best : ∀ ⦃y⦄ ⦃A : Groups W t⦄, State D U y A →
    Best (total (firstCost D) B) (total (edgesIn D) B)
      (total (firstCost D) A) (total (edgesIn D) A)

lemma State.sub (h : State D U x B) (i : Fin t) : B i ⊆ U :=
  fun z hz => (h.cover z).mpr (.inr ⟨i,hz⟩)

lemma State.disjoint (h : State D U x B) (hne : i ≠ j) : Disjoint (B i) (B j) :=
  disjoint_left.mpr fun _ hi hj => hne (h.unique hi hj)

lemma coloring_groups (ht : 1 ≤ t) (B : Groups W t)
    (hbi : ∀ i, BipartiteOn D (B i)) (hcov : ∀ z ∈ U, ∃ i, z ∈ B i) :
    ∃ c : W → Fin (2*t), ProperOn D U c := by
  have pick (z : W) : ∃ i, z ∈ U → z ∈ B i := by
    by_cases hz : z ∈ U
    · obtain ⟨i,hi⟩ := hcov z hz
      exact ⟨i,fun _ => hi⟩
    · exact ⟨⟨0,ht⟩,fun h => (hz h).elim⟩
  let owner := fun z => (pick z).choose
  let c := fun i => (hbi i).choose
  refine ⟨fun z => finProdFinEquiv (c (owner z) z, owner z), ?_⟩
  intro a ha b hb hab he
  have h := Prod.mk.inj (finProdFinEquiv.injective he)
  have h₁ : a ∈ B (owner a) := (pick a).choose_spec ha
  have h₂ : b ∈ B (owner b) := (pick b).choose_spec hb
  have heq : owner a = owner b := h.2
  have he' : c (owner a) a = c (owner b) b := h.1
  rw [heq] at h₁ he'
  exact (hbi (owner b)).choose_spec h₁ h₂ hab he'

lemma State.minimize [Fintype W] (h : State D U x B) :
    ∃ y A, Optimal D U y (A : Groups W t) := by
  let P : Set (W × Groups W t) := {a | State D U a.1 a.2}
  let f := fun a : W × Groups W t => total (firstCost D) a.2
  let g := fun a : W × Groups W t => total (edgesIn D) a.2
  obtain ⟨a,ha,ha'⟩ := Set.exists_min_image P f (Set.toFinite P) ⟨(x,B),h⟩
  let Q := {b ∈ P | f b = f a}
  obtain ⟨b,⟨hb,he⟩,hb'⟩ := Set.exists_min_image Q g (Set.toFinite Q) ⟨a,ha,rfl⟩
  refine ⟨b.1,b.2,hb,?_⟩
  intro y A hA hl
  have hle : f a ≤ f (y,A) := ha' (y,A) hA
  change f (y,A) ≤ f b at hl
  have heq : f (y,A) = f a := le_antisymm (hl.trans he.le) hle
  exact ⟨he.trans heq.symm,hb' (y,A) ⟨hA,heq⟩⟩

lemma total_update (g : Finset W → ℕ) (B : Groups W t) (i : Fin t) (A : Finset W) :
    total g (Function.update B i A) + g (B i) = total g B + g A := by
  unfold total
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => g (B j)) (mem_univ i),
    Function.update_self]
  have he : (∑ j ∈ univ.erase i, g (Function.update B i A j)) =
      ∑ j ∈ univ.erase i, g (B j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  omega

lemma Optimal.replace (h : Optimal D U x B) {A : Groups W t} (ha : State D U y A)
    (h₁ : total (firstCost D) A = total (firstCost D) B)
    (h₂ : total (edgesIn D) A = total (edgesIn D) B) : Optimal D U y A := by
  refine ⟨ha,?_⟩
  intro z T ht
  rw [h₁,h₂]
  exact h.best ht

variable [DecidableEq W]

lemma state_of_partial (x : W) (hx : x ∈ U) {c : W → Fin (2*t)}
    (h : ProperOn D (U.erase x) c) : ∃ B : Groups W t, State D U x B := by
  let p := fun z => (@finProdFinEquiv 2 t).symm (c z)
  let B := fun i => (U.erase x).filter fun z => (p z).2 = i
  refine ⟨B,hx,?_,?_,?_,?_⟩
  · intro i
    simp [B]
  · intro z
    simp only [B,mem_filter,mem_erase]
    by_cases he : z = x
    · subst z
      exact iff_of_true hx (.inl rfl)
    · exact ⟨fun hz => .inr ⟨_,⟨he,hz⟩,rfl⟩,
        fun hh => ((hh.resolve_left he).choose_spec).1.2⟩
  · intro z i j hi hj
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  · intro i
    refine ⟨fun z => (p z).1,?_⟩
    intro z hz w hw ha he
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have heq : p z = p w := Prod.ext he (hz'.trans hw'.symm)
    exact h hz hw ha ((@finProdFinEquiv 2 t).symm.injective heq)

lemma State.blocked (h : State D U x B) (ht : 1 ≤ t)
    (hn : ¬ ∃ c : W → Fin (2*t), ProperOn D U c) (i : Fin t) :
    ¬ BipartiteOn D (insert x (B i)) := by
  intro hb
  let A := fun j => if j = i then insert x (B i) else B j
  apply hn
  apply coloring_groups ht A
  · intro j
    unfold A
    split
    · exact hb
    · exact h.bi j
  · intro z hz
    rcases (h.cover z).mp hz with rfl | ⟨j,hj⟩
    · exact ⟨i,by simp [A]⟩
    · refine ⟨j,?_⟩
      by_cases he : j = i
      · subst j
        simpa [A] using (mem_insert_of_mem hj : z ∈ insert x (B i))
      · simpa [A,he] using hj

lemma State.rotate (h : State D U x B) (i : Fin t) (hy : y ∈ insert x (B i))
    (hb : BipartiteOn D ((insert x (B i)).erase y)) :
    State D U y (Function.update B i ((insert x (B i)).erase y)) := by
  let A := Function.update B i ((insert x (B i)).erase y)
  have mem (z : W) (j : Fin t) :
      z ∈ A j ↔ (j = i ∧ z ≠ y ∧ (z = x ∨ z ∈ B i)) ∨ (j ≠ i ∧ z ∈ B j) := by
    by_cases e : j = i
    · subst j
      simp [A]
    · simp [A,e]
  have inU := (insert_subset h.hole (h.sub i)) hy
  have hy' := mem_insert.mp hy
  have hx := h.free
  have uniq : ∀ z a b, z ∈ B a → z ∈ B b → a = b := fun _ _ _ ha hb => h.unique ha hb
  refine ⟨inU,?_,?_,?_,?_⟩
  · intro j
    change y ∉ A j
    rw [mem]
    grind
  · intro z
    change z ∈ U ↔ z = y ∨ ∃ j, z ∈ A j
    constructor
    · intro hz
      by_cases e : z = y
      · exact .inl e
      rcases (h.cover z).mp hz with he | ⟨j,hj⟩
      · exact .inr ⟨i,(mem z i).mpr (.inl ⟨rfl,e,.inl he⟩)⟩
      · exact .inr ⟨j,(mem z j).mpr (by grind)⟩
    · rintro (rfl | ⟨j,hj⟩)
      · exact inU
      rcases (mem z j).mp hj with ⟨_,_,hh⟩ | ⟨_,hh⟩
      · exact (insert_subset h.hole (h.sub i)) (mem_insert.mpr hh)
      · exact h.sub j hh
  · intro z a b ha hb'
    have := (mem z a).mp ha
    have := (mem z b).mp hb'
    grind
  · intro j
    by_cases e : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne e]
      exact h.bi j

end ErdosNesetrilDelta4
