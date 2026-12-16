module

public import ErdosNesetrilDelta4.Completion

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q : Finset G.edgeSet}

/-- Choose the increasing orientation without accessing a quotient representative. -/
def orientPair (e : Sym2 V) : V × V :=
  Sym2.lift ⟨fun x y => (min x y,max x y),by intro x y; dsimp only; rw [min_comm,max_comm]⟩ e

omit [Fintype V] [DecidableRel G.Adj] in
lemma oriented (e : G.edgeSet) :
    ∃ h : G.Adj (orientPair e.val).1 (orientPair e.val).2, e = site h := by
  obtain ⟨x,y,h,rfl⟩ := site_cases e
  change ∃ h' : G.Adj (min x y) (max x y), site h = site h'
  rcases le_total x y with hxy|hyx
  · rw [min_eq_left hxy,max_eq_right hxy]
    exact ⟨h,rfl⟩
  · rw [min_eq_right hyx,max_eq_left hyx]
    exact ⟨h.symm,(site_swap h).symm⟩

def incidence (e : G.edgeSet) : ℕ :=
  (countAt G (orientPair e.val).1 (orientPair e.val).2).card

lemma incidence_correct (hn : NoHubs G) {e : G.edgeSet} (ht : ¬Triangular e) :
    incidence e = (oppositeSites e).card := by
  obtain ⟨h,he⟩ := oriented e
  have he' : ¬Triangular (site h) := by rw [← he]; exact ht
  have hc := count_exact hn he'
  exact hc.symm.trans (congrArg (fun f : G.edgeSet => (oppositeSites f).card) he.symm)

def scaled (Q : Finset G.edgeSet) : ℕ :=
  ∑ e ∈ Q, 2520 / (6+incidence e)

lemma scaled_term (s : ℕ) (h : s ≤ 3) :
    (↑(2520 / (6+s) : ℕ) : ℚ) = 2520 * (1/(6+(s : ℚ))) := by
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl <;> norm_num

theorem scaled_exact (hd : ∀ z, G.degree z ≤ 4) (hn : NoHubs G)
    (ht : ∀ e ∈ Q, ¬Triangular e) : (scaled Q : ℚ) = 2520 * score Q := by
  rw [scaled,Nat.cast_sum,score,mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [incidence_correct hn (ht e he)]
  exact scaled_term _ (at_most_three hd hn e (ht e he))

def candidate (Q : Finset G.edgeSet) : Prop :=
  (∀ z, G.degree z ≤ 4) ∧
  (∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2) ∧
  (∀ e ∈ Q, ∀ f ∈ Q, e ≠ f → (conflictGraph G).Adj e f) ∧
  (∀ e ∈ Q, ¬ ∃ z, ∀ x ∈ e.val, G.Adj x z) ∧ 10 ≤ Q.card

instance (Q : Finset G.edgeSet) : Decidable (candidate Q) := by
  unfold candidate
  refine @instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ inferInstance
        (@instDecidableAnd _ _ (Finset.decidableDforallFinset) inferInstance)))

def checkLeaf (Q : Finset G.edgeSet) : Bool :=
  decide (candidate Q → scaled Q ≤ 3850)

theorem checkLeaf_exact : checkLeaf Q = false ↔ Obstruction G Q := by
  rw [checkLeaf,decide_eq_false_iff_not]
  constructor
  · intro h
    have hc : candidate Q := by
      by_contra hn
      exact h (fun ha => (hn ha).elim)
    obtain ⟨hd,hn,hq,ht,hq'⟩ := hc
    have hw : 3850 < scaled Q := lt_of_not_ge fun he => h (fun _ => he)
    have hw' : (3850 : ℚ) < scaled Q := by exact_mod_cast hw
    rw [scaled_exact hd hn ht] at hw'
    exact ⟨hd,hn,hq,ht,hq',by linarith⟩
  · intro h hpass
    have hle := hpass ⟨h.degree,h.hubs,h.clique,h.clean,h.large⟩
    have hle' : (scaled Q : ℚ) ≤ 3850 := by exact_mod_cast hle
    rw [scaled_exact h.degree h.hubs h.clean] at hle'
    exact h.heavy.not_ge (by linarith)

theorem finite_failure {W : Type*} [Fintype W] [DecidableEq W] {D : SimpleGraph W}
    [DecidableRel D.Adj] {T : Finset D.edgeSet} (h : Obstruction D T) :
    ∃ n ≤ 17, ∃ F : SimpleGraph (Fin n), ∃ inst : DecidableRel F.Adj,
      ∃ R : Finset F.edgeSet, 10 ≤ R.card ∧ R.card ≤ 14 ∧
        @checkLeaf (Fin n) _ _ F inst R = false := by
  obtain ⟨n,hn,F,inst,R,hr,hm,_⟩ := h.small
  exact ⟨n,hn,F,inst,R,hr.large,hm,(@checkLeaf_exact (Fin n) _ _ F inst R).mpr hr⟩

end ErdosNesetrilDelta4.Appendix
