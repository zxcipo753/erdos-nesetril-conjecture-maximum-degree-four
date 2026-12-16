module

public import ErdosNesetrilDelta4.Conflict

@[expose] public section

namespace ErdosNesetrilDelta4

open Finset SimpleGraph
open scoped Classical

variable {W : Type*} {D : SimpleGraph W} {k : ℕ}

/-- A total array, with constraints only on the assigned set. -/
def ProperOn (D : SimpleGraph W) (S : Finset W) (c : W → Fin k) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → D.Adj x y → c x ≠ c y

lemma ProperOn.mono {S T : Finset W} {c : W → Fin k}
    (h : ProperOn D S c) (hT : T ⊆ S) : ProperOn D T c :=
  fun _ hx _ hy => h (hT hx) (hT hy)

lemma ProperOn.coloring [Fintype W] {c : W → Fin k} (h : ProperOn D univ c) :
    ∃ d : D.Coloring (Fin k), ∀ x, d x = c x :=
  ⟨Coloring.mk c (fun ha => h (mem_univ _) (mem_univ _) ha), fun _ => rfl⟩

lemma ProperOn.induced {S : Finset W} {c : W → Fin k} (h : ProperOn D S c) :
    Nonempty ((D.induce (S : Set W)).Coloring (Fin k)) :=
  ⟨Coloring.mk (fun x => c x.val) (fun {x y} ha => h x.property y.property ha)⟩

lemma array_of_induced {S : Finset W} (c : (D.induce (S : Set W)).Coloring (Fin (k+1))) :
    ∃ d : W → Fin (k+1), ProperOn D S d ∧ ∀ x : (S : Set W), d x = c x := by
  let d := fun x : W => if h : x ∈ S then c ⟨x,h⟩ else 0
  have hd : ∀ x : (S : Set W), d x = c x := fun x => dite_eq_left x.property
  refine ⟨d, ?_, hd⟩
  intro x hx y hy ha
  rw [hd ⟨x,hx⟩, hd ⟨y,hy⟩]
  exact c.valid ha

noncomputable def available (D : SimpleGraph W) (S : Finset W)
    (c : W → Fin k) (x : W) : Finset (Fin k) :=
  univ \ (contacts D S x).image c

lemma available_iff {S : Finset W} {c : W → Fin k} {x : W} {i : Fin k} :
    i ∈ available D S c x ↔ ∀ y ∈ S, D.Adj x y → i ≠ c y := by
  simp only [available, mem_sdiff, mem_univ, true_and, mem_image, mem_contacts]
  grind

lemma available_card (D : SimpleGraph W) (S : Finset W) (c : W → Fin k) (x : W) :
    k ≤ (available D S c x).card + (contacts D S x).card := by
  rw [available, card_univ_sdiff, Fintype.card_fin]
  have h : ((contacts D S x).image c).card ≤ (contacts D S x).card := card_image_le
  omega

lemma ProperOn.extend_block [DecidableEq W] {S T : Finset W} {c : W → Fin k}
    (h : ProperOn D S c) (hd : Disjoint T S) (f : T → Fin k)
    (hf : ∀ x : T, f x ∈ available D S c x)
    (hgood : ∀ x y : T, D.Adj x.val y.val → f x ≠ f y) :
    ∃ d, ProperOn D (S ∪ T) d ∧ ∀ x ∈ S, d x = c x := by
  let d := fun x : W => if hx : x ∈ T then f ⟨x,hx⟩ else c x
  have hold : ∀ x ∈ S, d x = c x :=
    fun _ hx => dite_eq_right (fun ht => disjoint_left.mp hd ht hx)
  have hnew : ∀ x : T, d x.val = f x := fun x => dite_eq_left x.property
  refine ⟨d, ?_, hold⟩
  intro x hx y hy ha
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · rw [hold x hx, hold y hy]
    exact h hx hy ha
  · rw [hold x hx, hnew ⟨y,hy⟩]
    exact (available_iff.mp (hf ⟨y,hy⟩) x hx ha.symm).symm
  · rw [hnew ⟨x,hx⟩, hold y hy]
    exact available_iff.mp (hf ⟨x,hx⟩) y hy ha
  · rw [hnew ⟨x,hx⟩, hnew ⟨y,hy⟩]
    exact hgood _ _ ha

lemma ProperOn.greedy [DecidableEq W] {S : Finset W} {c : W → Fin k} {x : W}
    (h : ProperOn D S c) (hx : x ∉ S) (hdeg : (contacts D S x).card < k) :
    ∃ d, ProperOn D (insert x S) d ∧ ∀ y ∈ S, d y = c y := by
  have hp := available_card D S c x
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (available D S c x).card by omega)
  rw [← singleton_union, union_comm]
  apply h.extend_block (disjoint_singleton_left.mpr hx) (fun _ => i)
  · intro y
    rwa [mem_singleton.mp y.property]
  · intro y z h'
    exact (h'.ne ((mem_singleton.mp y.property).trans (mem_singleton.mp z.property).symm)).elim

/-- An inclusion-minimal uncolorable induced subgraph has minimum degree at least k. -/
theorem minimal_core [DecidableEq W] (D : SimpleGraph W) (U : Finset W)
    (h : ¬ ∃ c : W → Fin k, ProperOn D U c) :
    ∃ S ⊆ U, (¬ ∃ c : W → Fin k, ProperOn D S c) ∧
      (∀ T ⊂ S, ∃ c : W → Fin k, ProperOn D T c) ∧
      ∀ x ∈ S, k ≤ (contacts D S x).card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hall : ∀ T ⊂ U, ∃ c : W → Fin k, ProperOn D T c
    · refine ⟨U, Subset.rfl, h, hall, ?_⟩
      intro x hx
      by_contra! hd
      obtain ⟨c, hc⟩ := hall _ (erase_ssubset hx)
      have hlt := lt_of_le_of_lt (card_le_card (contacts_mono D (erase_subset x U) x)) hd
      obtain ⟨d, hd', _⟩ := hc.greedy (notMem_erase _ _) hlt
      rw [insert_erase hx] at hd'
      exact h ⟨d, hd'⟩
    · push Not at hall
      obtain ⟨T,hT,hn⟩ := hall
      obtain ⟨S,hS,hgood⟩ := ih T hT (by rintro ⟨c,hc⟩; exact hn c hc)
      exact ⟨S, Subset.trans hS hT.1, hgood⟩

end ErdosNesetrilDelta4
