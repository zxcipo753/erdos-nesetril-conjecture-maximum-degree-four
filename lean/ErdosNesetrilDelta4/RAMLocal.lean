module

public import ErdosNesetrilDelta4.RAMDescent

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Board

open Finset
open scoped Classical

abbrev Ink (α : Type*) := α × α → Palette
abbrev Trial := Fin 16 → Palette

variable {α : Type*} {b c : Board α}

def Good (b : Board α) (v : Ink α) := ProperOn b.conflict b.sites v

structure Extends [LinearOrder α] (b c : Board α) : Prop where
  small : (b.sites \ c.sites).card ≤ 16
  extend : ∀ v, c.Good v → ∃ d, b.Good d ∧ ∀ e ∈ b.sites, e ∈ c.sites → d e = v e

lemma same [LinearOrder α] (b : Board α) : b.Extends b :=
  ⟨by simp,fun v hv => ⟨v,hv,fun _ _ _ => rfl⟩⟩

noncomputable def offset (k : α × α → ℕ) (s : Finset (α × α)) (x : α × α) :=
  (s.filter fun y => k y < k x).card

noncomputable def label (k : α × α → ℕ) (s : Finset (α × α)) (x : α × α) : Fin 16 :=
  ⟨min 15 (offset k s x),by omega⟩

lemma label_inj {k : α × α → ℕ} (hk : Function.Injective k) {s : Finset (α × α)}
    (hs : s.card ≤ 16) : Set.InjOn (label k s) (s : Set (α × α)) := by
  have mono (x y : α × α) (hx : x ∈ s) (hy : y ∈ s) (he : k x < k y) :
      label k s x < label k s y := by
    have f : offset k s x < offset k s y := by
      apply card_lt_card
      have sub : s.filter (fun a => k a < k x) ⊆ s.filter (fun a => k a < k y) := by
        intro z hz
        obtain ⟨l,r⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨l,r.trans he⟩
      exact (ssubset_iff_of_subset sub).mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,by simp⟩
    have g : offset k s y < s.card := by
      apply card_lt_card
      exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨y,hy,by simp⟩
    unfold label
    change min 15 (offset k s x) < min 15 (offset k s y)
    omega
  intro x hx y hy he
  rcases lt_trichotomy (k x) (k y) with a|a|a
  · exact ((mono x y hx hy a).ne he).elim
  · exact hk a
  exact ((mono y x hy hx a).ne he.symm).elim

variable [LinearOrder α]

noncomputable def applyTrial (k : α × α → ℕ) (b c : Board α) (v : Ink α) (p : Trial) : Ink α :=
  fun x => if x ∈ c.sites then v x else p (label k (b.sites \ c.sites) x)

lemma trials_exists : ∃ l : List Trial, ∀ p, p ∈ l :=
  ⟨(Finset.univ : Finset Trial).toList, fun p => mem_toList.mpr (mem_univ p)⟩

noncomputable def trials : List Trial :=
  trials_exists.choose

lemma all_trials (p : Trial) : p ∈ trials :=
  trials_exists.choose_spec p

noncomputable def restore (k : α × α → ℕ) (b c : Board α) (v : Ink α) :=
  match Search.scan trials (fun p => b.Good (applyTrial k b c v p)) with
  | none => v
  | some p => applyTrial k b c v p

theorem Extends.ok (h : b.Extends c) {k : α × α → ℕ} (hk : Function.Injective k)
    {v : Ink α} (hv : c.Good v) : b.Good (restore k b c v) := by
  obtain ⟨d,hd,keep⟩ := h.extend v hv
  let s := b.sites \ c.sites
  let p : Trial := fun i => if ha : ∃ x ∈ s, label k s x = i then d ha.choose else 0
  have eq (x : α × α) (hx : x ∈ b.sites) : applyTrial k b c v p x = d x := by
    by_cases hc : x ∈ c.sites
    · exact (ite_eq_left hc).trans (keep x hx hc).symm
    have hm : x ∈ s := mem_sdiff.mpr ⟨hx,hc⟩
    have he : ∃ y ∈ s, label k s y = label k s x := ⟨x,hm,rfl⟩
    rw [applyTrial,ite_eq_right hc]
    change p (label k s x) = _
    rw [show p (label k s x) = d he.choose from dite_eq_left he]
    exact congrArg d (label_inj hk h.small he.choose_spec.1 hm he.choose_spec.2)
  have ok : b.Good (applyTrial k b c v p) := by
    intro x hx y hy adj
    rw [eq x hx,eq y hy]
    exact hd hx hy adj
  unfold restore
  cases e : Search.scan trials (fun a => b.Good (applyTrial k b c v a)) with
  | none => exact (Search.miss _ _ e _ (all_trials p) ok).elim
  | some a => exact Search.hit trials (fun a => b.Good (applyTrial k b c v a)) e

end ErdosNesetrilDelta4.RAM.Board
