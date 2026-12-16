module

public import ErdosNesetrilDelta4.Rotation

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} {D : SimpleGraph W} {C S : Finset W} {x : W}

lemma sum_cross_swap (D : SimpleGraph W) (A B : Finset W) (p : W → ℕ) :
    (∑ i ∈ A, ∑ j ∈ contacts D B i, p j) =
      ∑ j ∈ B, (contacts D A j).card * p j := by
  unfold contacts
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [fun i => D.adj_comm i j, ← sum_filter, sum_const, smul_eq_mul]

lemma ProperOn.side_volume {c : W → Fin 2} (h : ProperOn D S c) :
    (∑ i ∈ S, (contacts D S i).card * (c i).val) = edgesIn D S := by
  have single (i : W) (hi : i ∈ S) :
      (contacts D S i).card * (c i).val + (∑ j ∈ contacts D S i, (c j).val) =
      (contacts D S i).card := by
    have hsum (j : W) (hj : j ∈ contacts D S i) : (c i).val + (c j).val = 1 := by
      have hne := h hi (mem_contacts.mp hj).1 (mem_contacts.mp hj).2
      omega
    have he := sum_const_nat hsum
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at he
    exact he
  have he : (∑ i ∈ S, ((contacts D S i).card * (c i).val +
      (∑ j ∈ contacts D S i, (c j).val))) = volume D S := sum_congr rfl single
  rw [sum_add_distrib, sum_cross_swap, volume_eq] at he
  omega

/-- A connected, induced, two-regular graph of odd order. -/
structure OddCircuit (D : SimpleGraph W) (C : Finset W) : Prop extends Linked D C where
  regular : ∀ z ∈ C, (contacts D C z).card = 2
  odd : Odd C.card

lemma regular_edges (hr : ∀ z ∈ C, (contacts D C z).card = 2) :
    edgesIn D C = C.card := by
  have he : volume D C = C.card * 2 := sum_const_nat hr
  rw [volume_eq] at he
  omega

variable [DecidableEq W]

lemma blocked_neighbor_color {c : W → Fin 2} (h : ProperOn D S c) (hx : x ∉ S)
    (hn : ¬ BipartiteOn D (insert x S)) (i : Fin 2) :
    ∃ y ∈ contacts D S x, c y = i := by
  by_contra! hmiss
  have ha : i ∈ available D S c x :=
    available_iff.mpr fun y hy hxy => (hmiss y (mem_contacts.mpr ⟨hy,hxy⟩)).symm
  have hdis : Disjoint {x} S := disjoint_singleton_left.mpr hx
  obtain ⟨d,hd,_⟩ := h.extend_block hdis (fun _ => i)
    (fun y => by rwa [mem_singleton.mp y.property])
    (fun y z h' => (h'.ne ((mem_singleton.mp y.property).trans
      (mem_singleton.mp z.property).symm)).elim)
  rw [union_comm, singleton_union] at hd
  exact hn ⟨d,hd⟩

lemma circuit_after_deletion (hc : Linked D C) (hr : ∀ z ∈ C, (contacts D C z).card = 2)
    (hx : x ∈ C) (hn : ¬ BipartiteOn D C) (hb : BipartiteOn D (C.erase x)) :
    OddCircuit D C ∧ EvenTreeSize D (C.erase x) := by
  obtain ⟨c,hc'⟩ := hb
  have hv := regular_edges hr
  have he := edges_erase D hx
  rw [hr x hx, hv] at he
  have hcard := card_erase_add_one hx
  have hn' : ¬ BipartiteOn D (insert x (C.erase x)) := by rwa [insert_erase hx]
  obtain ⟨a,ha,h0⟩ := blocked_neighbor_color hc' (notMem_erase _ _) hn' 0
  obtain ⟨b,hb,h1⟩ := blocked_neighbor_color hc' (notMem_erase _ _) hn' 1
  have hab : a ≠ b := by
    intro e
    rw [e,h1] at h0
    contradiction
  have heq : contacts D (C.erase x) x = {a,b} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset ha (singleton_subset_iff.mpr hb)
    · rw [erase_self_contacts,hr x hx,card_pair hab]
  have hsum : (∑ i ∈ contacts D (C.erase x) x, (c i).val) = 1 := by
    rw [heq, sum_pair hab, h0, h1]
    rfl
  have hsplit : (∑ z ∈ C, ∑ i ∈ contacts D (C.erase x) z, (c i).val) =
      1 + edgesIn D (C.erase x) := by
    rw [← add_sum_erase _ _ hx, hsum, sum_cross_swap, hc'.side_volume]
  rw [sum_cross_swap] at hsplit
  have htop : (∑ i ∈ C.erase x, (contacts D C i).card * (c i).val) =
      2 * ∑ i ∈ C.erase x, (c i).val := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [hr i (mem_erase.mp hi).2]
  rw [htop] at hsplit
  refine ⟨⟨hc,hr,?_⟩,?_,?_⟩
  · rw [Nat.odd_iff]
    omega
  · rw [Nat.even_iff]
    omega
  · omega

lemma OddCircuit.path (hc : OddCircuit D C) (hx : x ∈ C) :
    EvenTreeSize D (C.erase x) := by
  have he := edges_erase D hx
  rw [hc.regular x hx,regular_edges hc.regular] at he
  have hcard := card_erase_add_one hx
  have ho := Nat.odd_iff.mp hc.odd
  exact ⟨Nat.even_iff.mpr (by omega),by omega⟩

omit [DecidableEq W] in
lemma OddCircuit.size (hc : OddCircuit D C) : C.card = 3 ∨ 5 ≤ C.card := by
  obtain ⟨x,hx⟩ := hc.ne
  have h := card_le_card (show contacts D C x ⊆ C from filter_subset _ _)
  rw [hc.regular _ hx] at h
  have := Nat.odd_iff.mp hc.odd
  omega

end ErdosNesetrilDelta4
