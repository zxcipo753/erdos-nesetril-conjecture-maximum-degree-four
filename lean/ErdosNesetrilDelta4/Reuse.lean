module

public import ErdosNesetrilDelta4.HubLists

@[expose] public section

namespace ErdosNesetrilDelta4.Hub

open Finset SimpleGraph
open scoped Classical

variable {W : Type*} [DecidableEq W] {D : SimpleGraph W} {E M : Finset W}

lemma fill {c : W → Palette} (h : ProperOn D E c)
    (hd : ∀ x ∈ M, (contacts D (E ∪ M) x).card < 20) :
    ∃ d, ProperOn D (E ∪ M) d ∧ ∀ x ∈ E, d x = c x := by
  induction M using Finset.induction_on generalizing E c with
  | empty => exact ⟨c,by simpa using h,fun _ _ => rfl⟩
  | @insert x T _ ih =>
    rw [union_insert] at hd ⊢
    have hsub : E ∪ T ⊆ insert x (E ∪ T) := subset_insert _ _
    obtain ⟨d,hd',he⟩ := ih h (fun y hy =>
      lt_of_le_of_lt (card_le_card (contacts_mono D hsub y)) (hd y (mem_insert_of_mem hy)))
    by_cases hx : x ∈ E ∪ T
    · rw [insert_eq_of_mem hx]
      exact ⟨d,hd',he⟩
    obtain ⟨f,hf,hfd⟩ := hd'.greedy hx (lt_of_le_of_lt
      (card_le_card (contacts_mono D hsub x)) (hd x (mem_insert_self _ _)))
    exact ⟨f,hf,fun y hy => (hfd _ (mem_union_left _ hy)).trans (he _ hy)⟩

def Seed (D : SimpleGraph W) (M : Finset W) (L : W → Finset Palette) (r : ℕ) : Prop :=
  ∃ S ⊆ M, ∃ f : W → Palette, ProperOn D S f ∧ (∀ x ∈ S, f x ∈ L x) ∧
    (S.image f).card + r ≤ S.card

omit [DecidableEq W] in
lemma Seed.empty (D : SimpleGraph W) (M : Finset W) (L : W → Finset Palette) :
    Seed D M L 0 :=
  ⟨∅,empty_subset _,fun _ => 0,fun _ hx => (notMem_empty _ hx).elim,by simp,by simp⟩

lemma pair_proper {x y : W} (h : ¬ D.Adj x y) (c : Palette) :
    ProperOn D {x,y} (fun _ => c) := by
  intro u hu v hv ha
  simp only [mem_insert,mem_singleton] at hu hv
  have := ha.ne
  have := ha.symm
  grind

lemma Seed.pair {x y : W} {L : W → Finset Palette} {c : Palette}
    (hx : x ∈ M) (hy : y ∈ M) (hne : x ≠ y) (h : ¬D.Adj x y)
    (hc : c ∈ L x) (hc' : c ∈ L y) : Seed D M L 1 := by
  refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),fun _ => c,pair_proper h c,?_,?_⟩
  · simp [hc,hc']
  · rw [card_pair hne]
    simp

lemma Seed.twice {x y u v : W} {L : W → Finset Palette} {c d : Palette}
    (hx : x ∈ M) (hy : y ∈ M) (hne : x ≠ y) (h : ¬D.Adj x y)
    (hc : c ∈ L x) (hc' : c ∈ L y)
    (hu : u ∈ M \ {x,y}) (hv : v ∈ M \ {x,y}) (hne' : u ≠ v) (h' : ¬D.Adj u v)
    (hd : d ∈ (L u).erase c) (hd' : d ∈ (L v).erase c) : Seed D M L 2 := by
  let S : Finset W := {x,y}
  let T : Finset W := {u,v}
  have hs : S ⊆ M := insert_subset hx (singleton_subset_iff.mpr hy)
  have ht : T ⊆ M \ S := insert_subset hu (singleton_subset_iff.mpr hv)
  have hdis : Disjoint S T := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (ht hb)).2 ha
  let f := fun z => if z ∈ S then c else d
  have fs : ∀ z ∈ S, f z = c := fun _ hz => ite_eq_left hz
  have ft : ∀ z ∈ T, f z = d :=
    fun _ hz => ite_eq_right (mem_sdiff.mp (ht hz)).2
  have hs' : ∀ z ∈ S, c ∈ L z := by simp [S,hc,hc']
  have ht' : ∀ z ∈ T, d ∈ L z := by simp [T,(mem_erase.mp hd).2,(mem_erase.mp hd').2]
  refine ⟨S ∪ T,union_subset hs (ht.trans sdiff_subset),f,?_,?_,?_⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · rw [fs _ ha,fs _ hb]
      exact pair_proper h c ha hb hab
    · rw [fs _ ha,ft _ hb]
      exact (mem_erase.mp hd).1.symm
    · rw [ft _ ha,fs _ hb]
      exact (mem_erase.mp hd).1
    · rw [ft _ ha,ft _ hb]
      exact pair_proper h' d ha hb hab
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · rw [fs _ ha]
      exact hs' _ ha
    · rw [ft _ ha]
      exact ht' _ ha
  · have him : (S ∪ T).image f ⊆ {c,d} := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      rw [mem_insert,mem_singleton]
      exact (mem_union.mp ha).imp (fs a) (ft a)
    have hle := card_le_card him
    rw [card_pair (mem_erase.mp hd).1.symm] at hle
    rw [card_union_of_disjoint hdis,show S.card = 2 from card_pair hne,
      show T.card = 2 from card_pair hne']
    omega

lemma Seed.complete {r : ℕ} {c : W → Palette} (h : ProperOn D E c)
    (hd : ∀ x ∈ M, (contacts D (E ∪ M) x).card < 20) (hm : Disjoint M E)
    (seed : Seed D M (available D E c) r) :
    ∃ d, ProperOn D (E ∪ M) d ∧ (∀ x ∈ E, d x = c x) ∧ (M.image d).card + r ≤ M.card := by
  obtain ⟨S,hs,f,hf,hL,hr⟩ := seed
  let b := fun x => if x ∈ S then f x else c x
  have bs : ∀ x ∈ S, b x = f x := fun _ hx => ite_eq_left hx
  have be : ∀ x ∈ E, b x = c x :=
    fun _ hx => ite_eq_right (fun hz => disjoint_left.mp hm (hs hz) hx)
  have hb : ProperOn D (E ∪ S) b := by
    intro x hx y hy ha
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · rw [be _ hx,be _ hy]
      exact h hx hy ha
    · rw [be _ hx,bs _ hy]
      exact (available_iff.mp (hL _ hy) _ hx ha.symm).symm
    · rw [bs _ hx,be _ hy]
      exact available_iff.mp (hL _ hx) _ hy ha
    · rw [bs _ hx,bs _ hy]
      exact hf hx hy ha
  have heq : E ∪ S ∪ M = E ∪ M := by rw [union_assoc,union_eq_right.mpr hs]
  obtain ⟨d,hp,he⟩ := fill (M := M) hb (by rw [heq]; exact hd)
  rw [heq] at hp
  refine ⟨d,hp,fun x hx => (he _ (mem_union_left _ hx)).trans (be _ hx),?_⟩
  have hi : M.image d ⊆ S.image f ∪ (M \ S).image d := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    by_cases ht : x ∈ S
    · exact mem_union_left _ (mem_image.mpr
        ⟨x,ht,((he _ (mem_union_right _ ht)).trans (bs _ ht)).symm⟩)
    exact mem_union_right _ (mem_image_of_mem d (mem_sdiff.mpr ⟨hx,ht⟩))
  have := (card_le_card hi).trans (card_union_le _ _)
  have hh : ((M \ S).image d).card ≤ (M \ S).card := card_image_le
  have := card_sdiff_add_card_eq_card hs
  omega

lemma repeat_twice (D : SimpleGraph W) (M : Finset W) (L : W → Finset Palette)
    (P : Finset Palette) (hs : ∀ x ∈ M, L x ⊆ P)
    (h₁ : ∀ x ∈ M, 1 ≤ (contacts D M x).card)
    (hp : P.card = 14) (hm : M.card = 8)
    (hl : ∀ x ∈ M, 3*(contacts D M x).card + 2 ≤ (L x).card) : Seed D M L 2 := by
  obtain ⟨x,hx,y,hy,hne,hxy,c,hc,hc'⟩ :=
    first_repeat D M L P hs h₁ (.inr ⟨hp,by omega,hl⟩)
  let S : Finset W := M \ {x,y}
  have ht : S ⊆ M := sdiff_subset
  have hcard : S.card = 6 := by
    unfold S
    rw [card_sdiff_of_subset (insert_subset hx (singleton_subset_iff.mpr hy)),card_pair hne,hm]
  have hp' : (P.erase c).card = 13 := by rw [card_erase_of_mem (hs _ hx hc),hp]
  have drop : ∃ z ∈ S, (contacts D S z).card < (contacts D M z).card := by
    obtain ⟨z,hz⟩ := card_pos.mp (h₁ _ hx)
    obtain ⟨hz,hxz⟩ := mem_contacts.mp hz
    have hn : z ≠ y := fun h => hxy (h ▸ hxz)
    refine ⟨z,mem_sdiff.mpr ⟨hz,by simp [hxz.ne.symm,hn]⟩,card_lt_card ?_⟩
    apply (ssubset_iff_of_subset (contacts_mono D ht z)).mpr
    exact ⟨x,mem_contacts.mpr ⟨hx,hxz.symm⟩,fun h =>
      (mem_sdiff.mp (mem_contacts.mp h).1).2 (mem_insert_self _ _)⟩
  have hl' (z : W) (hz : z ∈ S) :
      3*(contacts D M z).card + 1 ≤ ((L z).erase c).card := by
    have := hl z (ht hz)
    have : (L z).card - 1 ≤ ((L z).erase c).card := pred_card_le_card_erase
    omega
  obtain ⟨u,hu,v,hv,huv,hn,d,hd,hd'⟩ := second_repeat D M S (fun z => (L z).erase c)
    (P.erase c) (fun z hz => erase_subset_erase c (hs z (ht hz))) ht hcard hp'
    (fun z hz => h₁ z (ht hz)) hl' drop
  exact Seed.twice hx hy hne hxy hc hc' hu hv huv hn hd hd'

end ErdosNesetrilDelta4.Hub
