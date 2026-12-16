module

public import ErdosNesetrilDelta4.LeafScore

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- The count uses distinct neighbors at one end. This is monotone under
inclusion of neighbor tables, even before all the joins have been inserted. -/
def hits (A : V → Finset V) (a b : V) : Finset V :=
  (A b).filter fun x => x ≠ a ∧ 2 ≤ (A x ∩ A a).card

def Covers (R : V → Finset V) (L : List (V × V)) : Prop :=
  ∀ x y, y ∈ R x → (x,y) ∈ L ∨ (y,x) ∈ L

def total (w : V → V → ℕ) (L : List (V × V)) : ℕ :=
  (L.map fun e => w e.1 e.2).sum

/-- A counterexample in incidence form. Extra occurrences in a cover are
harmless since the summands are nonnegative. -/
structure Model (V : Type*) [DecidableEq V] (r : ℕ) where
  A : V → Finset V
  R : V → Finset V
  w : V → V → ℕ
  rev : ∀ {a b}, b ∈ A a → a ∈ A b
  loop : ∀ a, a ∉ A a
  flip : ∀ {a b}, b ∈ R a → a ∈ R b
  sub : ∀ {a b}, b ∈ R a → b ∈ A a
  four : ∀ a, (A a).card ≤ 4
  cap : ∀ a, (R a).card ≤ r
  two : ∀ {a b}, a ≠ b → (A a ∩ A b).card ≤ 2
  clean : ∀ {a b x}, b ∈ R a → x ∈ A a → x ∉ A b
  meet : ∀ {a b x y}, b ∈ R a → y ∈ R x →
    x ∈ A a ∨ y ∈ A a ∨ x ∈ A b ∨ y ∈ A b
  pay : ∀ {a b}, b ∈ R a → w a b ≤ 2520 / (6 + (hits A a b).card)
  bad : ∀ L, Covers R L → 10 ≤ L.length ∧ 3850 < total w L

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Q : Finset G.edgeSet}

noncomputable def value (Q : Finset G.edgeSet) (a b : V) : ℕ :=
  if h : Mark Q a b then 2520 / (6+(oppositeSites (site h.adj)).card) else 0

omit [DecidableEq V] in
lemma value_eq {x y : V} (h : Mark Q x y) :
    value Q x y = 2520 / (6+(oppositeSites (site h.adj)).card) := dite_eq_left h

noncomputable def red (Q : Finset G.edgeSet) (x : V) :=
  (G.neighborFinset x).filter (Mark Q x)

omit [DecidableEq V] in
lemma red_iff {x y : V} : y ∈ red Q x ↔ Mark Q x y :=
  mem_filter.trans (and_iff_right_of_imp fun h => (G.mem_neighborFinset _ _).mpr h.adj)

lemma charge_cover (h : Obstruction G Q) (L : List (V × V)) (hc : Covers (red Q) L) :
    10 ≤ L.length ∧ 3850 < total (value Q) L := by
  have pick (e : G.edgeSet) (he : e ∈ Q) :
      ∃ p ∈ L, s(p.1,p.2) = e.val ∧
        value Q p.1 p.2 = 2520 / (6+(oppositeSites e).card) := by
    obtain ⟨x,y,hxy,rfl⟩ := site_cases e
    have m : Mark Q x y := ⟨hxy,he⟩
    rcases hc x y (red_iff.mpr m) with hp|hp
    · exact ⟨(x,y),hp,rfl,value_eq m⟩
    · refine ⟨(y,x),hp,Sym2.eq_swap,?_⟩
      change value Q y x = _
      rw [value_eq m.rev,site_swap hxy]
  choose f hf he hw using (fun e : Q => pick e.val e.property)
  have hi : Function.Injective f := by
    intro e g eq
    exact Subtype.ext (Subtype.ext ((he e).symm.trans (by rw [eq]; exact he g)))
  have hs : univ.image f ⊆ L.toFinset := by
    intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact List.mem_toFinset.mpr (hf e)
  have size := (card_le_card hs).trans (List.toFinset_card_le L)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at size
  refine ⟨h.large.trans size,?_⟩
  let v := fun p : V × V => value Q p.1 p.2
  have hl (T : List (V × V)) : (∑ p ∈ T.toFinset, v p) ≤ (T.map v).sum := by
    induction T with
    | nil => simp
    | cons p T ih =>
      rw [List.toFinset_cons,List.map_cons,List.sum_cons]
      by_cases hp : p ∈ T.toFinset
      · rw [insert_eq_of_mem hp]; omega
      rw [sum_insert hp]
      exact Nat.add_le_add_left ih _
  have hi' := (sum_le_sum_of_subset (f := v) hs).trans (hl L)
  rw [sum_image hi.injOn] at hi'
  have hs' : (∑ e : Q, v (f e)) = ∑ e ∈ Q, 2520 / (6+(oppositeSites e).card) := by
    rw [← sum_attach Q]
    exact sum_congr rfl fun e _ => hw e
  rw [hs'] at hi'
  refine lt_of_lt_of_le ?_ hi'
  have hg : (3850 : ℚ) < 2520 * score Q := by linarith [h.heavy]
  have hsum : (↑(∑ e ∈ Q, 2520 / (6+(oppositeSites e).card) : ℕ) : ℚ) = 2520 * score Q := by
    rw [Nat.cast_sum,score,mul_sum]
    exact sum_congr rfl fun e he' => scaled_term _ (at_most_three h.degree h.hubs e (h.clean e he'))
  rw [← hsum] at hg
  exact_mod_cast hg

theorem model_of_bad (h : Obstruction G Q) :
    ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ ∃ M : Model V r, ∃ v, (M.R v).card = r := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < Q.card by have := h.large; omega)
  obtain ⟨a,b,hab,rfl⟩ := site_cases e
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun x => (red Q x).card) ⟨a,mem_univ _⟩
  let r := (red Q v).card
  have cap (x : V) : (red Q x).card ≤ r := hv x (mem_univ _)
  have low : 2 ≤ r := by
    by_contra hn
    have ht := matching_bound h.degree Q h.clique fun x => by
      rw [red_neighbors]
      exact (cap x).trans (by omega)
    have := h.large
    omega
  have four (x : V) : (G.neighborFinset x).card ≤ 4 := by
    rw [card_neighborFinset_eq_degree]
    exact h.degree x
  refine ⟨r,low,(card_filter_le _ _).trans (four v),
    ⟨fun x => G.neighborFinset x,red Q,value Q,?_,?_,?_,?_,four,cap,fun hne => h.hubs _ _ hne,
      ?_,?_,?_,charge_cover h⟩,v,rfl⟩
  · intro x y hy
    simpa only [mem_neighborFinset] using ((G.mem_neighborFinset _ _).mp hy).symm
  · intro x
    simp
  · intro x y hy
    exact red_iff.mpr (red_iff.mp hy).rev
  · intro x y hy
    exact (mem_filter.mp hy).1
  · intro x y z hy hx hz
    have m := red_iff.mp hy
    exact h.clean _ m.mem (triangular_iff.mpr
      ⟨z,(G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp hz⟩)
  · intro x y i j hy hj
    have m := red_iff.mp hy
    have n := red_iff.mp hj
    have hc := Mark.reach h.clique m n
    have hxy := m.adj
    have hyx := hxy.symm
    simp only [mem_neighborFinset]
    grind
  · intro x y hy
    have m := red_iff.mp hy
    have hh : hits (fun x => G.neighborFinset x) x y = countAt G x y := by
      ext i
      simp only [hits,countAt,mem_filter,mem_erase]
      by_cases hn : i = x
      · simp [hn]
      rw [inter_comm (G.neighborFinset i)]
      have := h.hubs x i (Ne.symm hn)
      grind
    rw [value_eq m,hh,count_exact h.hubs (h.clean _ m.mem)]

end ErdosNesetrilDelta4.Appendix.Tree
