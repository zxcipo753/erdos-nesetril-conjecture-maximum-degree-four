module

public import ErdosNesetrilDelta4.Components
public import ErdosNesetrilDelta4.PathWeight

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} {D : SimpleGraph W} {S A B : Finset W} {x : W}

noncomputable def volume (D : SimpleGraph W) (S : Finset W) : ℕ :=
  ∑ z ∈ S, (contacts D S z).card

noncomputable def edgesIn (D : SimpleGraph W) (S : Finset W) : ℕ := volume D S / 2

lemma volume_insert [DecidableEq W] (D : SimpleGraph W) (hx : x ∉ S) :
    volume D (insert x S) = volume D S + 2 * (contacts D S x).card := by
  have step (y : W) : (contacts D (insert x S) y).card =
      (contacts D S y).card + if D.Adj x y then 1 else 0 := by
    by_cases h : D.Adj x y
    · have hn : x ∉ contacts D S y := fun k => hx (mem_contacts.mp k).1
      rw [ite_eq_left h,contacts_insert _ _ _ _ h.symm,card_insert_of_notMem hn]
    · rw [ite_eq_right h,contacts_same_of_miss _ _ (fun k => h k.symm),add_zero]
  unfold volume
  rw [sum_insert hx, contacts_same_of_miss _ _ D.irrefl]
  simp_rw [step]
  rw [sum_add_distrib, sum_boole, Nat.cast_id]
  unfold contacts
  have hcard : (S.filter fun y => D.Adj x y).card = (S.filter (D.Adj x)).card := by
    congr 1
  omega

lemma volume_eq (D : SimpleGraph W) (S : Finset W) : volume D S = 2 * edgesIn D S := by
  induction S using Finset.induction_on with
  | empty => simp [volume,edgesIn]
  | @insert x S hx ih =>
    unfold edgesIn at ih ⊢
    rw [volume_insert _ hx]
    omega

lemma edgesIn_insert [DecidableEq W] (D : SimpleGraph W) (hx : x ∉ S) :
    edgesIn D (insert x S) = edgesIn D S + (contacts D S x).card := by
  have h := volume_insert D hx
  rw [volume_eq,volume_eq] at h
  omega

lemma edgesIn_pieces (D : SimpleGraph W) (S : Finset W) :
    edgesIn D S = ∑ C ∈ pieces D S, edgesIn D C := by
  have h : volume D S = ∑ C ∈ pieces D S, volume D C := by
    unfold volume
    rw [sum_pieces D S]
    exact sum_congr rfl fun _ hc =>
      sum_congr rfl fun _ hx => congrArg card ((mem_pieces.mp hc).contacts_eq hx)
  simp_rw [volume_eq] at h
  rw [← mul_sum] at h
  omega

/-- On a component the tree test is the connected edge-count criterion. -/
def EvenTreeSize (D : SimpleGraph W) (C : Finset W) : Prop :=
  Even C.card ∧ edgesIn D C + 1 = C.card

noncomputable def bonus (D : SimpleGraph W) (S : Finset W) : ℕ :=
  ((pieces D S).filter (EvenTreeSize D)).card

lemma bonus_le (D : SimpleGraph W) (S : Finset W) :
    bonus D S ≤ (pieces D S).card := card_filter_le _ _

lemma bonus_saturated (h : bonus D S = (pieces D S).card) :
    Even S.card ∧ edgesIn D S + (pieces D S).card = S.card := by
  have he : ∀ C ∈ pieces D S, EvenTreeSize D C := filter_eq_self.mp
    (eq_of_subset_of_card_le (filter_subset _ _) h.ge)
  constructor
  · rw [← card_pieces_sum D S]
    have hsum : ∀ T : Finset (Finset W), (∀ C ∈ T, Even C.card) → Even (∑ C ∈ T, C.card) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert C P hC ih =>
        rw [sum_insert hC]
        exact (hT C (mem_insert_self _ _)).add (ih fun K hK => hT K (mem_insert_of_mem hK))
    exact hsum _ fun C hC => (he C hC).1
  · have ht : (∑ C ∈ pieces D S, (edgesIn D C + 1)) = ∑ C ∈ pieces D S, C.card :=
      sum_congr rfl (fun C hC => (he C hC).2)
    rw [sum_add_distrib, ← edgesIn_pieces, card_pieces_sum] at ht
    simpa using ht

lemma bonus_one (h : Linked D S) (hsize : EvenTreeSize D S) : bonus D S = 1 := by
  rw [bonus, h.only, filter_singleton, ite_eq_left hsize, card_singleton]

lemma Apart.edges_union [DecidableEq W] (h : Apart D A B) :
    edgesIn D (A ∪ B) = edgesIn D A + edgesIn D B := by
  rw [edgesIn_pieces, h.pieces_union, sum_union h.pieces_disjoint, ← edgesIn_pieces,
    ← edgesIn_pieces]

lemma Apart.bonus_union [DecidableEq W] (h : Apart D A B) :
    bonus D (A ∪ B) = bonus D A + bonus D B := by
  unfold bonus
  rw [h.pieces_union, filter_union, card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) h.pieces_disjoint

lemma contacts_sum_pieces (D : SimpleGraph W) (S : Finset W) (x : W) :
    (∑ C ∈ pieces D S, (contacts D C x).card) = (contacts D S x).card := by
  simpa only [contacts, sum_boole, Nat.cast_id] using
    (sum_pieces D S fun y => if D.Adj x y then 1 else 0).symm

lemma many_contacts (D : SimpleGraph W) (S : Finset W) (x : W)
    (h : ∀ C ∈ pieces D S, ∃ y ∈ C, D.Adj x y) :
    (pieces D S).card ≤ (contacts D S x).card := by
  rw [← contacts_sum_pieces]
  have step (C : Finset W) (hc : C ∈ pieces D S) : 1 ≤ (contacts D C x).card := by
    obtain ⟨y,hy,hxy⟩ := h C hc
    exact card_pos.mpr ⟨y,mem_contacts.mpr ⟨hy,hxy⟩⟩
  simpa using sum_le_sum step

variable [DecidableEq W]

lemma Linked.delete_contacts (hc : Linked D S) (hx : x ∈ S) :
    (pieces D (S.erase x)).card ≤ (contacts D (S.erase x) x).card := by
  apply many_contacts
  intro C hC
  have hp := mem_pieces.mp hC
  obtain ⟨y,hy⟩ := hp.ne
  by_contra! h
  have hcl : ClosedIn D S (· ∈ C) := by
    intro i _ hi j hj hij
    have hn : j ≠ x := by
      rintro rfl
      exact h i hi hij.symm
    exact hp.closed (hp.sub hi) hi (mem_erase.mpr ⟨hn,hj⟩) hij
  have h' := hc.propagate hcl (erase_subset _ _ (hp.sub hy)) hy hx
  exact notMem_erase _ _ (hp.sub h')

lemma Linked.delete_bonus (hc : Linked D S) (hx : x ∈ S) (hev : Even S.card) :
    bonus D (S.erase x) + 1 ≤ (contacts D (S.erase x) x).card := by
  have h := hc.delete_contacts hx
  have h' := bonus_le D (S.erase x)
  have hn : bonus D (S.erase x) ≠ (pieces D (S.erase x)).card := by
    intro heq
    have ho := (bonus_saturated heq).1
    rw [Nat.even_iff] at ho hev
    have := card_erase_add_one hx
    omega
  omega

/-- Removing a vertex from an even tree costs at least two units of the first coordinate. -/
lemma even_tree_drop (hc : Linked D S) (ht : EvenTreeSize D S) (hx : x ∈ S) :
    edgesIn D (S.erase x) + bonus D (S.erase x) + 2 ≤ edgesIn D S + bonus D S := by
  have h := hc.delete_bonus hx ht.1
  have he := edgesIn_insert D (notMem_erase x S)
  rw [insert_erase hx] at he
  rw [bonus_one hc ht]
  omega

omit [DecidableEq W] in
/-- Equality in the order bound for the exchanged forest forces the old
connected component to have been an even tree as well. -/
lemma exchange_bonus {T : Finset W} {m : ℕ} (hc : Linked D S) (horder : T.card = S.card)
    (hedge : edgesIn D T + m = edgesIn D S) (hpieces : (pieces D T).card ≤ m + 1) :
    bonus D T ≤ bonus D S + m := by
  have h := bonus_le D T
  by_contra! hbad
  obtain ⟨hev,hed⟩ := bonus_saturated (show bonus D T = (pieces D T).card by omega)
  have ht : EvenTreeSize D S := ⟨horder ▸ hev, by omega⟩
  have := bonus_one hc ht
  omega

end ErdosNesetrilDelta4
