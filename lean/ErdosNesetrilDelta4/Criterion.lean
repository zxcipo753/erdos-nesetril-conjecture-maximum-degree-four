module

public import ErdosNesetrilDelta4.Comparison

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} [Fintype W] [DecidableEq W] {t : ℕ} {D : SimpleGraph W}
  [DecidableRel D.Adj] {U H : Finset W} {x : W} {B : Groups W t}
  {L : Finset (Label W t)} {T : W → Groups W t}

noncomputable def tightGroups (D : SimpleGraph W) (B : Groups W t) (x : W) : Finset (Fin t) :=
  univ.filter fun i => (contacts D (B i) x).card = 2

lemma State.contact_bound (h : State D U x B) :
    (∑ i, (contacts D (B i) x).card) ≤ D.degree x := by
  let N := fun i => contacts D (B i) x
  have hdis : (Set.univ : Set (Fin t)).PairwiseDisjoint N := by
    intro i _ j _ hn
    exact disjoint_left.mpr fun _ hi hj =>
      hn (h.unique (mem_contacts.mp hi).1 (mem_contacts.mp hj).1)
  have hsub : univ.biUnion N ⊆ D.neighborFinset x := by
    intro y hy
    obtain ⟨_,_,ha⟩ := mem_biUnion.mp hy
    exact (D.mem_neighborFinset _ _).mpr (mem_contacts.mp ha).2
  have hle := card_le_card hsub
  have hd : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint N := by
    rw [coe_univ]
    exact hdis
  rwa [card_biUnion hd,card_neighborFinset_eq_degree] at hle

lemma Calm.tight_count (h : Calm D U x B) :
    3*t ≤ D.degree x + (tightGroups D B x).card := by
  have step (i : Fin t) (_hi : i ∈ univ) : 3 ≤ (contacts D (B i) x).card +
      if (contacts D (B i) x).card = 2 then 1 else 0 := by
    have h2 := blocked_two (h.bi i) (h.free i) (h.blocked i)
    split <;> omega
  have hs := sum_le_sum step
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
    sum_boole,Nat.cast_id] at hs
  unfold tightGroups
  have hd := h.toState.contact_bound
  omega

lemma local_credit (check : ∀ z ∈ H, Calm D U z (T z))
    (closed : CompleteTests D H L T)
    (hd : ∀ z, D.degree z < 3*t) (hx : x ∈ H) :
    1 ≤ ((L.filter fun l => x ∈ testsAt D H T l).card : ℚ) * reciprocal t (D.degree x) := by
  have hs := check x hx
  let F := L.filter fun l => x ∈ testsAt D H T l
  have sub : tightGroups D (T x) x ⊆ F.image Prod.fst := by
    intro i hi
    obtain ⟨P,hp⟩ := hs.has_path (i := i) (mem_filter.mp hi).2
    obtain ⟨C,hC,hfit⟩ := closed x hx i P hp
    have hmem : x ∈ testsAt D H T (i, C) := by
      simp only [testsAt, mem_filter]
      exact ⟨hx, P, hp, hfit⟩
    exact mem_image.mpr ⟨(i,C),mem_filter.mpr ⟨hC,hmem⟩,rfl⟩
  have hle : (tightGroups D (T x) x).card ≤ F.card :=
    (card_le_card sub).trans card_image_le
  exact reciprocal_credit (hd x) ((hs.tight_count).trans (Nat.add_le_add_left hle _))

theorem Census.stuck_impossible (h : Census D U H L T)
    (check : ∀ z ∈ H, Calm D U z (T z)) (closed : CompleteTests D H L T)
    (hd : ∀ z, D.degree z < 3*t)
    (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) →
      (∑ z ∈ Q, reciprocal t (D.degree z)) ≤ 8/5) : False := by
  let p := fun z => reciprocal t (D.degree z)
  obtain ⟨l,hl,hh⟩ := expansion_count L (testsAt D H T) H p (fun l => l.2.card - 1)
    (fun _ _ _ hz => by simp only [testsAt, mem_filter] at hz; exact hz.1)
    (fun _ hx' => local_credit check closed hd hx') h.count
  exact hh.not_ge (h.support_weight check p hcl l hl)

/-- The root surplus contradicts the bound on the weight supported by each label. -/
theorem no_blocked_state (ht : 1 ≤ t) (hd : ∀ z, D.degree z < 3*t)
    (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) →
      (∑ z ∈ Q, reciprocal t (D.degree z)) ≤ 8/5) (hs : State D U x B) :
    ∃ c : W → Fin (2*t), ProperOn D U c := by
  by_contra hn
  obtain ⟨y,A,ha⟩ := hs.minimize
  have opt : ∀ z ∈ ({y} : Finset W), Optimal D U z A := by
    intro z hz
    rw [mem_singleton.mp hz]
    exact ha
  obtain ⟨H',L',T',h,closed,allopt⟩ := (single_test ha.toState).complete ht hn opt
  exact h.stuck_impossible (fun z hz => (allopt z hz).calm ht hn) closed hd hcl

/-- Theorem 2, in its stronger prefix form. All weights may be taken in
the original graph. No critical subgraph is required in this induction. -/
theorem color_prefix (ht : 1 ≤ t) (hd : ∀ z, D.degree z < 3*t)
    (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) →
      (∑ z ∈ Q, reciprocal t (D.degree z)) ≤ 8/5) (S : Finset W) :
    ∃ c : W → Fin (2*t), ProperOn D S c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,by omega⟩,by simp [ProperOn]⟩
  | @insert x S hx ih =>
    obtain ⟨c,hc⟩ := ih
    have he : ProperOn D ((insert x S).erase x) c := by rwa [erase_insert hx]
    obtain ⟨B,hB⟩ := state_of_partial x (mem_insert_self _ _) he
    exact no_blocked_state ht hd hcl hB

theorem criterion_proof (ht : 1 ≤ t) (hd : ∀ z, D.degree z < 3*t)
    (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) →
      (∑ z ∈ Q, (1 : ℚ)/(3 * (t : ℚ) - D.degree z)) ≤ 8/5) :
    Nonempty (D.Coloring (Fin (2*t))) := by
  obtain ⟨_,hc⟩ := color_prefix ht hd hcl univ
  obtain ⟨c,_⟩ := hc.coloring
  exact ⟨c⟩

theorem color_by_profile (hd : ∀ z, D.degree z ≤ 24)
    (hq : ∀ Q : Finset W, D.IsClique (Q : Set W) →
      Q.card ≤ 10 ∧ (Q.filter fun z => D.degree z = 24).card ≤ 7) :
    Nonempty (D.Coloring (Fin 20)) := by
  apply criterion_proof (D := D) (t := 10) (by decide) (fun z => by have := hd z; omega)
  intro Q h
  obtain ⟨hs,hf⟩ := hq Q h
  obtain ⟨hw,hlt⟩ := weight_67_42 (fun z => D.degree z) Q (fun x _ => hd x) hs hf
  exact hw.trans hlt.le

end ErdosNesetrilDelta4
