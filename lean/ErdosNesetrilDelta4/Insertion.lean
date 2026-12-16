module

public import ErdosNesetrilDelta4.Machine

@[expose] public section

namespace ErdosNesetrilDelta4.Search

open SimpleGraph Finset

variable {W : Type*} [LinearOrder W] {t : ℕ} {S : Finset W} {D : SimpleGraph W}
  [DecidableRel D.Adj] {B : Groups W t} {x : W}

def owner (ht : 1 ≤ t) (B : Groups W t) (x : W) : Fin t :=
  let I := univ.filter fun i => x ∈ B i
  if h : I.Nonempty then I.min' h else ⟨0,ht⟩

def paint (D : SimpleGraph W) [DecidableRel D.Adj] (ht : 1 ≤ t) (B : Groups W t)
    (x : W) : Fin (2*t) :=
  let i := owner ht B x
  finProdFinEquiv (parity D (B i) x,i)

lemma paint_ok (ht : 1 ≤ t) (h : Done D S B) : ProperOn D S (paint D ht B) := by
  have owns (y : W) (hy : y ∈ S) : y ∈ B (owner ht B y) := by
    obtain ⟨i,hi⟩ := h.2 y hy
    have hn : (univ.filter fun j => y ∈ B j).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    unfold owner
    dsimp only
    rw [dite_eq_left hn]
    exact (mem_filter.mp (min'_mem _ hn)).2
  intro y hy z hz ha he
  have eq := Prod.mk.inj (finProdFinEquiv.injective he)
  have hi : owner ht B y = owner ht B z := eq.2
  have hp : parity D (B (owner ht B y)) y = parity D (B (owner ht B z)) z := eq.1
  have hy' := owns _ hy
  rw [hi] at hp hy'
  exact parity_proper (h.1 _) hy' (owns _ hz) ha hp

def paired (S : Finset W) (c : W → Fin (2*t)) : Groups W t :=
  fun i => S.filter fun z => ((@finProdFinEquiv 2 t).symm (c z)).2 = i

omit [DecidableRel D.Adj] in
lemma paired_ok {c : W → Fin (2*t)} (hc : ProperOn D S c) (hx : x ∉ S) :
    State D (insert x S) x (paired S c) := by
  let f := fun z => (@finProdFinEquiv 2 t).symm (c z)
  refine ⟨mem_insert_self _ _,?_,?_,?_,?_⟩
  · intro i
    exact fun hi => hx (mem_filter.mp hi).1
  · intro z
    rw [mem_insert]
    constructor
    · rintro (h|h)
      · exact .inl h
      · exact .inr ⟨(f z).2,mem_filter.mpr ⟨h,rfl⟩⟩
    · rintro (h|⟨i,h⟩)
      · exact .inl h
      · exact .inr (mem_filter.mp h).1
  · intro z i j hi hj
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  · intro i
    refine ⟨fun z => (f z).1,?_⟩
    intro y hy z hz ha he
    obtain ⟨hy,hi⟩ := mem_filter.mp hy
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    have h' : f y = f z := Prod.ext he (hi.trans hj.symm)
    exact hc hy hz ha ((@finProdFinEquiv 2 t).symm.injective h')

variable [Fintype W] {d : ℕ}

abbrev Prefix (W : Type*) (t : ℕ) := Finset W × (W → Fin (2*t))

def extend (D : SimpleGraph W) [DecidableRel D.Adj] (d : ℕ) (ht : 1 ≤ t)
    (x : W) (a : Prefix W t) : Prefix W t :=
  let S := a.1
  if x ∈ S then a else
    let U := insert x S
    let A := result D U x (paired S a.2) ((d/2+1)*U.card)
    (U,cache ⟨0,by omega⟩ (paint D ht A))

def prefixes (D : SimpleGraph W) [DecidableRel D.Adj] (d : ℕ) (ht : 1 ≤ t)
    (L : List W) : Prefix W t :=
  L.foldr (extend D d ht) (∅,fun _ => ⟨0,by omega⟩)

theorem prefixes_ok (hd : ∀ z, D.degree z ≤ d) (ht : 1 ≤ t)
    (hdeg : ∀ z, D.degree z < 3*t)
    (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) →
      (∑ z ∈ Q, reciprocal t (D.degree z)) ≤ 8/5) (L : List W) :
    (prefixes D d ht L).1 = L.toFinset ∧ ProperOn D L.toFinset (prefixes D d ht L).2 := by
  induction L with
  | nil => exact ⟨rfl,by simp [ProperOn]⟩
  | cons x L ih =>
    have hc : ProperOn D (prefixes D d ht L).1 (prefixes D d ht L).2 := by
      rw [ih.1]
      exact ih.2
    rw [List.toFinset_cons,← ih.1]
    let a := prefixes D d ht L
    change (extend D d ht x a).1 = insert x a.1 ∧
      ProperOn D (insert x a.1) (extend D d ht x a).2
    by_cases hx : x ∈ a.1
    · simp only [extend,ite_eq_left hx,insert_eq_of_mem hx,true_and]
      exact hc
    · have hdone := result_done hd hdeg hcl (paired_ok hc hx)
      simp only [extend,ite_eq_right hx,cache_eq,true_and]
      exact paint_ok ht hdone

/-- Section 5.1 on the explicitly ordered vertex type. -/
def color (D : SimpleGraph W) [DecidableRel D.Adj] (d : ℕ) (ht : 1 ≤ t) : W → Fin (2*t) :=
  (prefixes D d ht (enumeration W)).2

theorem color_ok (hd : ∀ z, D.degree z ≤ d) (ht : 1 ≤ t)
    (hdeg : ∀ z, D.degree z < 3*t)
    (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) →
      (∑ z ∈ Q, reciprocal t (D.degree z)) ≤ 8/5) :
    ProperOn D univ (color D d ht) := by
  have he : (enumeration W).toFinset = univ := by
    ext z
    rw [List.mem_toFinset,enumeration,mem_sort]
  have hc := (prefixes_ok hd ht hdeg hcl (enumeration W)).2
  rwa [he] at hc

/-- The two scans of a turn have the same length. This counts candidate
tests at the insertion level. It excludes the cost of evaluating one test. -/
def scanBudget (W : Type*) [Fintype W] [LinearOrder W] (d t : ℕ) : ℕ :=
  (enumeration W).length * turns (Fintype.card W) ((d/2+1)*Fintype.card W) *
    (2*(tickets W t).length)

theorem scan_polynomial (W : Type*) [Fintype W] [LinearOrder W] (d t : ℕ) :
    let n := Fintype.card W
    scanBudget W d t = n * (((d/2+1)*n+1)^2*(n+1)) * (2*(n^3*t^2)) := by
  rw [scanBudget,ticket_count,enumeration,length_sort,card_univ]
  rfl

theorem quartic_scan_budget (W : Type*) [Fintype W] [LinearOrder W] :
    let n := Fintype.card W
    scanBudget W 24 10 = 200*n^4*(13*n+1)^2*(n+1) := by
  rw [scan_polynomial]
  norm_num
  ring

end ErdosNesetrilDelta4.Search
