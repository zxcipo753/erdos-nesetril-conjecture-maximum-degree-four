module

public import ErdosNesetrilDelta4.Weights

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} [DecidableEq W] {D : SimpleGraph W} {C X : Finset W}

def replaceCenter (C : Finset W) (f : W → W) (x : W) : Finset W :=
  insert x (C.erase (f x))

lemma contacts_delete_count (D : SimpleGraph W) (C : Finset W) (x y : W) :
    (contacts D C x).card ≤ (contacts D (C.erase y) x).card + 1 := by
  rw [contacts_erase]
  have := pred_card_le_card_erase (s := contacts D C x) (a := y)
  omega

lemma contacts_same_of_miss (D : SimpleGraph W) (C : Finset W) {x y : W}
    (h : ¬D.Adj x y) : contacts D (insert y C) x = contacts D C x := by
  ext a
  simp only [mem_contacts,mem_insert]
  grind

lemma replacement_neighbors {i x j : W} (hi : i ∈ C) (hij : D.Adj i j) (d : (contacts D C j).card = 2)
    (d' : (contacts D (insert x (C.erase i)) j).card = 2) : D.Adj x j := by
  by_contra h
  rw [contacts_same_of_miss _ _ (fun h' => h h'.symm), contacts_erase,
    card_erase_of_mem (mem_contacts.mpr ⟨hi,hij.symm⟩), d] at d'
  contradiction

/-- Checking every comparison rotation is equivalent to the three-contact test. -/
theorem transfer_iff (D : SimpleGraph W) (S : Finset W) (x : W)
    (h : (contacts D S x).Nonempty) :
    (∀ u ∈ S, 2 ≤ (contacts D (S.erase u) x).card) ↔ 3 ≤ (contacts D S x).card := by
  constructor
  · obtain ⟨u,hu⟩ := h
    intro ha
    specialize ha u (mem_contacts.mp hu).1
    rw [contacts_erase, card_erase_of_mem hu] at ha
    omega
  · intro ha u _
    have := contacts_delete_count D S x u
    omega

/-- A tight occurrence outside the witness cycle sees the omitted center. -/
lemma sees_center {f : W → W} {x : W}
    (h : 3 ≤ (contacts D C x).card)
    (d : (contacts D (replaceCenter C f x) x).card = 2) : D.Adj x (f x) := by
  by_contra hn
  have hn' : f x ∉ contacts D C x := fun k => hn (mem_contacts.mp k).2
  rw [replaceCenter, contacts_same_of_miss _ _ D.irrefl, contacts_erase,
    erase_eq_of_notMem hn'] at d
  omega

lemma lift_neighbors {f : W → W} (hf : ∀ x ∈ X, f x ∈ C)
    (hfix : ∀ x ∈ X, x ∈ C → f x = x)
    (hc : ∀ i ∈ C, (contacts D C i).card = 2)
    (hd : ∀ x ∈ X, ∀ j ∈ replaceCenter C f x,
      (contacts D (replaceCenter C f x) j).card = 2)
    (ht : ∀ x ∈ X, x ∉ C → 3 ≤ (contacts D C x).card)
    {x j : W} (hx : x ∈ X) (hj : j ∈ C) (hn : x ≠ j)
    (h : f x = j ∨ D.Adj (f x) j) : D.Adj x j := by
  by_cases hxc : x ∈ C
  · rw [hfix x hx hxc] at h
    exact h.resolve_left hn
  rcases h with heq | ha
  · rw [← heq]
    exact sees_center (ht x hx hxc) (hd x hx x (mem_insert_self _ _))
  · have hj' : j ∈ replaceCenter C f x :=
      mem_insert_of_mem (mem_erase.mpr ⟨ha.ne.symm,hj⟩)
    exact replacement_neighbors (hf x hx) ha (hc j hj) (hd x hx j hj')

/-- Adjacency lifts from consecutive or equal centers to the corresponding fibers. -/
lemma support_join {f : W → W} (hf : ∀ x ∈ X, f x ∈ C)
    (hfix : ∀ x ∈ X, x ∈ C → f x = x)
    (hc : ∀ i ∈ C, (contacts D C i).card = 2)
    (hd : ∀ x ∈ X, ∀ j ∈ replaceCenter C f x,
      (contacts D (replaceCenter C f x) j).card = 2)
    (ht : ∀ x ∈ X, x ∉ C → 3 ≤ (contacts D C x).card)
    (htr : ∀ y ∈ X, ∀ x ∈ X, x ∉ replaceCenter C f y →
      3 ≤ (contacts D (replaceCenter C f y) x).card)
    {x y : W} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (h : f x = f y ∨ D.Adj (f x) (f y)) : D.Adj x y := by
  by_cases hyc : y ∈ C
  · rw [hfix y hy hyc] at h
    exact lift_neighbors hf hfix hc hd ht hx hyc hne h
  by_cases hxc : x ∈ C
  · rw [hfix x hx hxc] at h
    exact (lift_neighbors hf hfix hc hd ht hy hxc hne.symm
      (h.imp Eq.symm (fun ha => ha.symm))).symm
  have hxy : x ≠ f y := fun e => hxc (e.symm ▸ hf y hy)
  have ha := lift_neighbors hf hfix hc hd ht hx (hf y hy) hxy h
  have h3 := htr y hy x hx (by
    simp only [replaceCenter,mem_insert,mem_erase]
    grind)
  have h2 := hd x hx x (mem_insert_self _ _)
  rw [replaceCenter, contacts_same_of_miss _ _ D.irrefl] at h2
  by_contra hmiss
  rw [replaceCenter, contacts_same_of_miss _ _ hmiss, contacts_erase,
    card_erase_of_mem (mem_contacts.mpr ⟨hf y hy,ha⟩)] at h3
  have := contacts_delete_count D C x (f x)
  omega

omit [DecidableEq W] in
lemma two_regular_weight (p : W → ℚ) (hc : ∀ i ∈ C, (contacts D C i).card = 2)
    (hpair : ∀ i ∈ C, ∀ j ∈ C, D.Adj i j → p i + p j ≤ 8/5) :
    (∑ i ∈ C, p i) ≤ 4 * C.card / 5 := by
  have aux (i : W) (hi : i ∈ C) :
      2 * p i + ∑ j ∈ contacts D C i, p j ≤ 2 * (8/5) := by
    have h := sum_le_sum (s := contacts D C i)
      (fun j hj => hpair i hi j (mem_contacts.mp hj).1 (mem_contacts.mp hj).2)
    rw [sum_add_distrib, sum_const, sum_const, hc i hi, nsmul_eq_mul, nsmul_eq_mul] at h
    norm_num at h ⊢
    exact h
  have h := sum_le_sum aux
  rw [sum_add_distrib, sum_contacts_swap, ← mul_sum, sum_const, nsmul_eq_mul] at h
  have he : (∑ i ∈ C, ((contacts D C i).card : ℚ) * p i) = 2 * ∑ i ∈ C, p i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [hc i hi]; norm_num
  rw [he] at h
  linarith

theorem path_weight_bound (p : W → ℚ) (f : W → W)
    (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) → (∑ x ∈ Q, p x) ≤ 8/5)
    (hf : ∀ x ∈ X, f x ∈ C)
    (hc : ∀ i ∈ C, (contacts D C i).card = 2)
    (hn : C.card = 3 ∨ 5 ≤ C.card)
    (hl : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f x = f y ∨ D.Adj (f x) (f y) → D.Adj x y) :
    (∑ x ∈ X, p x) ≤ (C.card : ℚ) - 1 := by
  rcases hn with h3 | h5
  · have clique : D.IsClique (X : Set W) := by
      intro x hx y hy hne
      apply hl x hx y hy hne
      by_cases he : f x = f y
      · exact .inl he
      have heq : contacts D C (f x) = C.erase (f x) := by
        apply eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨hz,ha⟩ := mem_contacts.mp hz
          exact mem_erase.mpr ⟨ha.ne.symm,hz⟩
        · rw [hc _ (hf x hx), card_erase_of_mem (hf x hx), h3]
      exact .inr (mem_contacts.mp (heq.symm ▸
        (mem_erase.mpr ⟨Ne.symm he,hf y hy⟩ : f y ∈ C.erase (f x)))).2
    exact (hcl X clique).trans (by rw [h3]; norm_num)
  let Y (i : W) := X.filter fun x => f x = i
  let m (i : W) := ∑ x ∈ Y i, p x
  have bound (i : W) (_hi : i ∈ C) (j : W) (_hj : j ∈ C) (ha : D.Adj i j) :
      m i + m j ≤ 8/5 := by
    have dis : Disjoint (Y i) (Y j) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      exact ha.ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    change (∑ x ∈ Y i, p x) + ∑ x ∈ Y j, p x ≤ 8/5
    rw [← sum_union dis]
    apply hcl
    intro x hx y hy hne
    change x ∈ Y i ∪ Y j at hx
    change y ∈ Y i ∪ Y j at hy
    simp only [Y,mem_union,mem_filter] at hx hy
    have hrev := ha.symm
    exact hl x (by grind) y (by grind) hne (by grind)
  have h := two_regular_weight m hc bound
  have eq : (∑ i ∈ C, m i) = ∑ x ∈ X, p x := sum_fiberwise_of_maps_to hf p
  rw [eq] at h
  have h5' : (5 : ℚ) ≤ C.card := by exact_mod_cast h5
  linarith

end ErdosNesetrilDelta4
