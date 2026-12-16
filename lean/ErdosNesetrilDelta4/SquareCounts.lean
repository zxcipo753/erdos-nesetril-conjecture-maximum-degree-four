module

public import ErdosNesetrilDelta4.DistinctRows

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b x y : V}

lemma orient {h : G.Adj a b} {e : G.edgeSet} (ho : Opposite (site h) e) :
    ∃ x y, Square G a b x y ∧ e.val = s(x,y) := by
  obtain ⟨u,v,x,y,he,hf,sq⟩ := ho
  change s(a,b) = s(u,v) at he
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst u <;> subst v
  · exact ⟨x,y,sq,hf⟩
  · exact ⟨y,x,sq.next.reverse,hf.trans Sym2.eq_swap⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def countAt (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :=
  ((G.neighborFinset b).erase a).filter fun x =>
    (G.neighborFinset a ∩ G.neighborFinset x).card = 2

lemma extension_iff (hn : NoHubs G) (h : G.Adj a b) :
    x ∈ countAt G a b ↔ ∃ y, Square G a b x y := by
  rw [countAt,mem_filter,mem_erase,mem_neighborFinset]
  constructor
  · rintro ⟨⟨hx,hbx⟩,he⟩
    obtain ⟨y,hy,hne⟩ := exists_mem_ne (show 1 <
      (G.neighborFinset a ∩ G.neighborFinset x).card by omega) b
    rw [mem_inter,mem_neighborFinset,mem_neighborFinset] at hy
    exact ⟨y,h,hbx,hy.2,hy.1.symm,hx.symm,hne.symm⟩
  · rintro ⟨y,sq⟩
    have hs : {b,y} ⊆ G.neighborFinset a ∩ G.neighborFinset x := by
      simp [insert_subset_iff,h,sq.vw.symm,sq.zu.symm,sq.wz]
    have hl := card_le_card hs
    rw [card_pair sq.vz] at hl
    exact ⟨⟨sq.uw.symm,sq.vw⟩,le_antisymm (hn _ _ sq.uw) hl⟩

lemma unique_extension (hn : NoHubs G) {z : V}
    (sq : Square G a b x y) (sq' : Square G a b x z) : y = z := by
  by_contra hne
  exact Patch.no_third hn sq.uw sq.vz sq'.vz hne sq.uv sq.zu.symm sq'.zu.symm
    sq.vw.symm sq.wz sq'.wz

theorem count_exact (hn : NoHubs G) {h : G.Adj a b} (ht : ¬ Triangular (site h)) :
    (oppositeSites (site h)).card = (countAt G a b).card := by
  have get (x : V) (hx : x ∈ countAt G a b) := (extension_iff hn h).mp hx
  let y := fun x hx => (get x hx).choose
  have sq (x : V) (hx : x ∈ countAt G a b) : Square G a b x (y x hx) :=
    (get x hx).choose_spec
  symm
  apply card_bij (fun x hx => site (sq x hx).wz)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,opposite_sites (sq x hx)⟩
  · intro x hx z hz he
    rcases site_eq_iff.mp he with he|he
    · exact he.1
    · exact (ht (triangular_iff.mpr ⟨x,he.1.symm ▸ (sq z hz).zu.symm,(sq x hx).vw⟩)).elim
  · intro e he
    obtain ⟨x,z,hs,heq⟩ := orient (mem_filter.mp he).2
    have hx := (extension_iff hn h).mpr ⟨z,hs⟩
    refine ⟨x,hx,Subtype.ext ?_⟩
    change s(x,y x hx) = e.val
    rw [heq,unique_extension hn (sq x hx) hs]

theorem incidence_formula (hn : NoHubs G) {h : G.Adj a b} (ht : ¬ Triangular (site h)) :
    (oppositeSites (site h)).card = ∑ x ∈ (G.neighborFinset b).erase a,
      ((G.neighborFinset a ∩ G.neighborFinset x).card - 1) := by
  rw [count_exact hn ht]
  have point (x : V) (hx : x ∈ (G.neighborFinset b).erase a) :
      (G.neighborFinset a ∩ G.neighborFinset x).card - 1 =
        if (G.neighborFinset a ∩ G.neighborFinset x).card = 2 then 1 else 0 := by
    have := hn a x (mem_erase.mp hx).1.symm
    split <;> omega
  rw [sum_congr rfl point,sum_boole,Nat.cast_id]
  congr 1

theorem at_most_three (h : ∀ z, G.degree z ≤ 4) (hn : NoHubs G) (e : G.edgeSet)
    (ht : ¬ Triangular e) : (oppositeSites e).card ≤ 3 := by
  obtain ⟨a,b,hab,rfl⟩ := site_cases e
  rw [count_exact hn ht,countAt]
  refine (card_filter_le _ _).trans ?_
  have := rim_side hab.symm
  have := h b
  omega

noncomputable def score (Q : Finset G.edgeSet) : ℚ :=
  ∑ e ∈ Q, (1 : ℚ) / (6 + (oppositeSites e).card)

lemma large_score (h : ∀ z, G.degree z ≤ 4) (hn : NoHubs G) {Q : Finset G.edgeSet}
    (ht : ∀ e ∈ Q, ¬Triangular e) (hc : 14 ≤ Q.card) : 55/36 < score Q := by
  have point (e : G.edgeSet) (he : e ∈ Q) :
      (1 : ℚ)/9 ≤ 1/(6+(oppositeSites e).card) := by
    have h' : ((oppositeSites e).card : ℚ) ≤ 3 := by
      exact_mod_cast at_most_three h hn e (ht e he)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  apply lt_of_lt_of_le _ (sum_le_sum point)
  rw [sum_const,nsmul_eq_mul]
  have hq : (14 : ℚ) ≤ Q.card := by exact_mod_cast hc
  linarith

end ErdosNesetrilDelta4.Appendix
