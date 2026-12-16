module

public import ErdosNesetrilDelta4.Tight

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} [DecidableEq W] {D : SimpleGraph W} {A B P : Finset W} {x y : W}

/-- Inserting x into a union of contacted components joins all of them. -/
lemma join_contacted (h : ∀ C ∈ pieces D A, (contacts D C x).Nonempty) :
    Linked D (insert x A) := by
  refine ⟨⟨x,mem_insert_self _ _⟩,?_⟩
  intro Q hQ a ha hqa b hb
  have both (z : W) (hz : z ∈ insert x A) : Q x ↔ Q z := by
    rcases mem_insert.mp hz with rfl | hz
    · rfl
    have hp := pieceAt_piece D hz
    obtain ⟨i,hi⟩ := h _ (mem_pieces.mpr hp)
    obtain ⟨hi,hxi⟩ := mem_contacts.mp hi
    have h' : ClosedIn D (pieceAt D A z) Q :=
      fun _ hu k _ hv huv => hQ (mem_insert_of_mem (hp.sub hu)) k (mem_insert_of_mem (hp.sub hv)) huv
    have hm := mem_insert_of_mem (b := x) (hp.sub hi)
    exact ⟨fun hqx => hp.propagate h' hi (hQ (mem_insert_self _ _) hqx hm hxi) (mem_pieceAt hz),
      fun hqz => hQ hm (hp.propagate h' (mem_pieceAt hz) hqz hi) (mem_insert_self _ _) hxi.symm⟩
  exact (both b hb).mp ((both a ha).mpr hqa)

lemma insert_contacted (hx : x ∉ A)
    (hs : ∀ C ∈ pieces D A, EvenTreeSize D C ∧ (contacts D C x).card = 1) :
    firstCost D (insert x A) = firstCost D A := by
  have hlink := join_contacted (D := D) (x := x) (A := A)
    (fun C hC => card_pos.mp (by rw [(hs C hC).2]; decide))
  have he : bonus D A = (pieces D A).card := by
    unfold bonus
    rw [filter_eq_self.mpr (fun C hC => (hs C hC).1)]
  have hev := Nat.even_iff.mp (bonus_saturated he).1
  have hn : ¬ EvenTreeSize D (insert x A) := by
    intro h
    have h' := Nat.even_iff.mp h.1
    rw [card_insert_of_notMem hx] at h'
    omega
  have hz : bonus D (insert x A) = 0 := by simp [bonus,hlink.only,hn]
  have hd : (contacts D A x).card = (pieces D A).card := by
    rw [← contacts_sum_pieces, sum_const_nat (fun C hC => (hs C hC).2),mul_one]
  rw [firstCost,firstCost,hz,add_zero,he,edgesIn_insert _ hx,hd]

lemma union_of_pieces {F : Finset (Finset W)} (hF : F ⊆ pieces D B) :
    pieces D (F.biUnion id) = F := by
  have hs : F.biUnion id ⊆ B :=
    biUnion_subset.mpr fun _ h => (mem_pieces.mp (hF h)).sub
  have keep (C : Finset W) (hc : C ∈ F) : Piece D (F.biUnion id) C :=
    (mem_pieces.mp (hF hc)).restrict (subset_biUnion_of_mem id hc) hs
  ext C
  rw [mem_pieces]
  refine ⟨fun h => ?_,keep C⟩
  obtain ⟨u,hu⟩ := h.ne
  obtain ⟨P,hp,hu'⟩ := mem_biUnion.mp (h.sub hu)
  rwa [h.same (keep _ hp) hu hu']

/-- The target pays exactly for all its new edges. Components with no
contact are left in the complement and their contributions cancel. -/
theorem transfer_target (hb : BipartiteOn D B) (hx : x ∉ B)
    (hs : ∀ C ∈ pieces D B, (contacts D C x).Nonempty →
      EvenTreeSize D C ∧ (contacts D C x).card = 1) :
    BipartiteOn D (insert x B) ∧ firstCost D (insert x B) = firstCost D B := by
  have small (C : Finset W) (hc : C ∈ pieces D B) : (contacts D C x).card ≤ 1 := by
    rcases (contacts D C x).eq_empty_or_nonempty with he | hn
    · simp [he]
    · exact (hs C hc hn).2.le
  refine ⟨hb.insert_sparse hx small,?_⟩
  let F := (pieces D B).filter fun C => (contacts D C x).Nonempty
  let A := F.biUnion id
  have hF : F ⊆ pieces D B := filter_subset _ _
  have sub : A ⊆ B := biUnion_subset.mpr fun _ h => (mem_pieces.mp (hF h)).sub
  have ht : firstCost D (insert x A) = firstCost D A := by
    apply insert_contacted (fun h => hx (sub h))
    intro C hc
    rw [show pieces D A = F from union_of_pieces hF] at hc
    exact hs _ (hF hc) (mem_filter.mp hc).2
  have hap : Apart D A (B \ A) := by
    intro i hi j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    obtain ⟨C,hc,hi'⟩ := mem_biUnion.mp hi
    have hp := mem_pieces.mp (hF hc)
    exact ⟨fun e => hn (e ▸ hi),
      fun h => hn (mem_biUnion.mpr ⟨C,hc,hp.closed (sub hi) hi' hj h⟩)⟩
  have hap' : Apart D (insert x A) (B \ A) := by
    intro i hi j hj
    rcases mem_insert.mp hi with he | hi
    · subst i
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      refine ⟨fun e => hx (e.symm ▸ hj),?_⟩
      intro ha
      have hm : j ∈ pieceAt D B j := mem_pieceAt hj
      exact hn (mem_biUnion.mpr ⟨pieceAt D B j,
        mem_filter.mpr ⟨mem_pieces.mpr (pieceAt_piece D hj),j,mem_contacts.mpr ⟨hm,ha⟩⟩,hm⟩)
    · exact hap hi hj
  have split (S R : Finset W) (ha : Apart D S R) :
      firstCost D (S ∪ R) = firstCost D S + firstCost D R := by
    unfold firstCost
    rw [ha.edges_union,ha.bonus_union]
    omega
  have h1 := split _ _ hap'
  have h2 := split _ _ hap
  rw [insert_union,union_sdiff_of_subset sub,ht] at h1
  rw [union_sdiff_of_subset sub] at h2
  exact h1.trans h2.symm

lemma transfer_source (hp : Piece D B P) (he : EvenTreeSize D P) (hx : x ∈ P) :
    firstCost D (B.erase x) + 2 ≤ firstCost D B := by
  have h := (hp.apart.split_cost hx).1
  rw [union_sdiff_of_subset hp.sub] at h
  have h' : firstCost D B = firstCost D P + firstCost D (B \ P) := by
    have h₁ := hp.apart.edges_union
    have h₂ := hp.apart.bonus_union
    rw [union_sdiff_of_subset hp.sub] at h₁ h₂
    unfold firstCost
    omega
  rw [h,h']
  have hdrop := even_tree_drop hp.toLinked he hx
  unfold firstCost
  omega

variable {t : ℕ} {G : Groups W t} {i j : Fin t} {U : Finset W}

lemma State.transfer (h : State D U y G) (hi : x ∉ G i) (hj : x ∈ G j)
    (hb : BipartiteOn D (insert x (G i))) :
    State D U y (Function.update (Function.update G i (insert x (G i))) j ((G j).erase x)) := by
  let T := Function.update (Function.update G i (insert x (G i))) j ((G j).erase x)
  have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
  have mem (z : W) (a : Fin t) : z ∈ T a ↔
      (z = x ∧ a = i) ∨ (z ≠ x ∧ z ∈ G a) := by
    by_cases he : a = j
    · subst a
      simp [T,hne.symm]
    rw [show T a = _ from Function.update_of_ne he _ _]
    by_cases ha : a = i
    · subst a
      rw [Function.update_self,mem_insert]
      grind
    rw [Function.update_of_ne ha]
    have hu : z ∈ G a → z ≠ x := by
      rintro hz rfl
      exact he (h.unique hz hj)
    grind
  have hxy : y ≠ x := fun e => h.free j (e.symm ▸ hj)
  refine ⟨h.hole,?_,?_,?_,?_⟩
  · intro a
    exact fun ha => ((mem y a).mp ha).elim (fun k => hxy k.1) (fun k => h.free a k.2)
  · intro z
    constructor
    · intro hz
      by_cases e : z = x
      · exact .inr ⟨i,(mem _ _).mpr (.inl ⟨e,rfl⟩)⟩
      rcases (h.cover z).mp hz with h' | ⟨a,ha⟩
      · exact .inl h'
      · exact .inr ⟨a,(mem _ _).mpr (.inr ⟨e,ha⟩)⟩
    · rintro (rfl | ⟨a,ha⟩)
      · exact h.hole
      rcases (mem z a).mp ha with k | k
      · exact k.1.symm ▸ h.sub j hj
      · exact h.sub a k.2
  · intro z a b ha hb'
    rcases (mem z a).mp ha with h₁ | h₁ <;> rcases (mem z b).mp hb' with h₂ | h₂
    · exact h₁.2.trans h₂.2.symm
    · exact (h₂.1 h₁.1).elim
    · exact (h₁.1 h₂.1).elim
    · exact h.unique h₁.2 h₂.2
  · intro a
    by_cases he : a = j
    · subst a
      rw [Function.update_self]
      exact (h.bi j).mono (erase_subset _ _)
    rw [Function.update_of_ne he]
    by_cases ha : a = i
    · subst a
      rwa [Function.update_self]
    · rw [Function.update_of_ne ha]
      exact h.bi a

theorem transfer_contradiction (h : State D U y G)
    (best : State D U y (shifted G i j x) → NoGain D G (shifted G i j x))
    (hi : x ∉ G i)
    (hp : Piece D (G j) P) (he : EvenTreeSize D P) (hx : x ∈ P)
    (hs : ∀ C ∈ pieces D (G i), (contacts D C x).Nonempty →
      EvenTreeSize D C ∧ (contacts D C x).card = 1) : False := by
  obtain ⟨hb,ht⟩ := transfer_target (h.bi i) hi hs
  have hj := hp.sub hx
  have hne : j ≠ i := fun e => hi (e ▸ hj)
  have hmin := best (h.transfer hi hj hb)
  unfold NoGain shifted at hmin
  have hd := transfer_source hp he hx
  have h₁ := total_update (firstCost D) G i (insert x (G i))
  have h₂ := total_update (firstCost D) (Function.update G i (insert x (G i))) j ((G j).erase x)
  rw [Function.update_of_ne hne] at h₂
  unfold Best at hmin
  omega

end ErdosNesetrilDelta4
