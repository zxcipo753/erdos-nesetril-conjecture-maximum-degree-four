module

public import ErdosNesetrilDelta4.Insertion
public import ErdosNesetrilDelta4.Conclusion
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace ErdosNesetrilDelta4.Construct

open Finset SimpleGraph

universe u

def least {α : Type*} [LinearOrder α] [Fintype α]
    (P : α → Prop) [DecidablePred P] (h : ∃ a, P a) : {a // P a} :=
  let S := univ.filter P
  have hs : S.Nonempty := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  ⟨S.min' hs,(mem_filter.mp (min'_mem S hs)).2⟩

@[instance_reducible]
def tableOrder (ι α : Type*) [Fintype ι] [LinearOrder ι] [LinearOrder α] :
    LinearOrder (ι → α) :=
  LinearOrder.lift' (fun f => (Search.enumeration ι).map f) (by
    intro f g he
    funext i
    exact List.map_inj_left.mp he i (by rw [Search.enumeration,mem_sort]; exact mem_univ _))

def table {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [LinearOrder α]
    (P : (ι → α) → Prop) [DecidablePred P] (h : ∃ f, P f) : {f // P f} :=
  letI := tableOrder ι α
  least P h

def edgeKey {V : Type*} [LinearOrder V] (e : Sym2 V) : List V :=
  e.toFinset.sort (· ≤ ·)

lemma edgeKey_inj {V : Type*} [LinearOrder V] : Function.Injective (@edgeKey V _) := by
  intro e f he
  apply Sym2.ext
  intro x
  have hm : x ∈ edgeKey e ↔ x ∈ edgeKey f := by rw [he]
  simpa only [edgeKey,mem_sort,Sym2.mem_toFinset] using hm

@[instance_reducible]
def siteOrder {V : Type*} [LinearOrder V] (G : SimpleGraph V) : LinearOrder G.edgeSet :=
  LinearOrder.lift' (fun e => edgeKey e.val) (edgeKey_inj.comp Subtype.val_injective)

scoped instance properDec {W : Type*} [Fintype W] [DecidableEq W]
    (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) (c : W → Palette) :
    Decidable (ProperOn D S c) := by
  unfold ProperOn
  infer_instance

scoped instance addDec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (h : a ≠ b) : DecidableRel (addLink G a b h).Adj := by
  intro x y
  change Decidable (G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
  infer_instance

abbrev Answer {V : Type u} (G : SimpleGraph V) (S : Finset G.edgeSet) :=
  {c : G.edgeSet → Palette // ProperOn (conflictGraph G) S c}

variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

def paste (c : G.edgeSet → Palette) (T : Finset G.edgeSet) (f : T → Palette) :
    G.edgeSet → Palette :=
  fun e => if h : e ∈ T then f ⟨e,h⟩ else c e

/-- A list search assigns only the missing sites. The old exterior is fixed. -/
def complete {S U : Finset G.edgeSet} (c : G.edgeSet → Palette)
    (cert : ∃ d, ProperOn (conflictGraph G) U d ∧ ∀ e ∈ S, d e = c e) :
    Answer G U := by
  let T := U \ S
  letI : LinearOrder T := LinearOrder.lift' (fun e => edgeKey e.val.val)
    (edgeKey_inj.comp (Subtype.val_injective.comp Subtype.val_injective))
  let P := fun f : T → Palette => ProperOn (conflictGraph G) U (paste c T f)
  have possible : ∃ f, P f := by
    obtain ⟨d,hd,he⟩ := cert
    let f := fun e : T => d e.val
    have agree (e : G.edgeSet) (hu : e ∈ U) : paste c T f e = d e := by
      by_cases h : e ∈ T
      · exact dite_eq_left h
      · have hs : e ∈ S := by
          by_contra hn
          exact h (mem_sdiff.mpr ⟨hu,hn⟩)
        exact (dite_eq_right h).trans (he _ hs).symm
    refine ⟨f,?_⟩
    intro e he' g hg ha
    rw [agree _ he',agree _ hg]
    exact hd he' hg ha
  let f := table P possible
  exact ⟨paste c T f.val,f.property⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem list_search_size (T : Finset G.edgeSet) (ht : T.card ≤ 16) :
    Fintype.card (T → Palette) ≤ 20^16 := by
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) ht

end ErdosNesetrilDelta4.Construct
