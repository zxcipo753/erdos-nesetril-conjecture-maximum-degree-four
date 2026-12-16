module

public import ErdosNesetrilDelta4.RAMLabels

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Board.Represents

open Finset SimpleGraph
open scoped Classical

variable {α : Type*} {V : Type*} [LinearOrder α] [Fintype α] [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset G.edgeSet}
  {f : V ↪ α} {b : Board α} (h : b.Represents f G U)
include h

lemma near (x : V) : b.near (f x) = (G.neighborFinset x).image f := by
  ext y
  rw [Board.near,mem_filter_univ,mem_image]
  constructor
  · intro e
    obtain ⟨z,rfl⟩ := (h.live _).mp (h.ends _ _ e).2
    exact ⟨z,(G.mem_neighborFinset _ _).mpr ((h.edge _ _).mp e),rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact (h.edge _ _).mpr ((G.mem_neighborFinset _ _).mp hz)

lemma degree (x : V) : (b.near (f x)).card = G.degree x := by
  rw [h.near,card_image_of_injective _ f.injective,card_neighborFinset_eq_degree]

lemma common (x y : V) : (b.common (f x) (f y)).card =
    (G.neighborFinset x ∩ G.neighborFinset y).card := by
  rw [Board.common,h.near,h.near,← image_inter _ _ f.injective,
    card_image_of_injective _ f.injective]

variable [LinearOrder V]

lemma conflictDegree (e : (U : Set G.edgeSet)) :
    b.conflict.degree (code f e.val) =
      ((conflictGraph G).induce (U : Set G.edgeSet)).degree e := by
  have eq (a : α × α) : b.conflict.neighborFinset a = contacts b.conflict b.sites a := by
    ext z
    rw [mem_neighborFinset,mem_contacts]
    exact ⟨fun ha => ⟨ha.2.1,ha⟩,And.right⟩
  rw [← card_neighborFinset_eq_degree,eq,contacts_degree_induce]
  exact (h.count e.property).trans (congrArg Finset.card (Search.neighbors_exact _ _ _))

/-- Pairs outside the live image are isolated. A clique meeting that
complement is a singleton. Every other clique lifts without degree loss. -/
lemma terminal (hr : ∀ v, G.degree v = 4) (a : Active G U)
    (hn : NoHubs G) (hp : NoPatch G) : Domain.Terminal b := by
  let X := (U : Set G.edgeSet)
  let H := (conflictGraph G).induce X
  let l : X → α × α := fun x => code f x.val
  have inj : Function.Injective l := (code_inj _ _).comp Subtype.val_injective
  have hd : ∀ z, H.degree z ≤ 24 := active_degree_bound (fun v => (hr v).le) U
  have d (z : α × α) : b.conflict.degree z ≤ 24 := by
    by_cases hz : z ∈ b.sites
    · rw [h.sites] at hz
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      exact (h.conflictDegree ⟨e,he⟩).trans_le (hd _)
    have eq : b.conflict.neighborFinset z = ∅ := by
      exact eq_empty_of_forall_notMem fun _ hm => hz ((mem_neighborFinset _ _ _).mp hm).1
    rw [← card_neighborFinset_eq_degree,eq,card_empty]
    exact Nat.zero_le _
  refine ⟨d,?_⟩
  intro Q hq
  by_cases sub : Q ⊆ b.sites
  · let T := univ.filter (fun z : X => l z ∈ Q)
    have eq : Q = T.image l := by
      ext z
      rw [mem_image]
      constructor
      · intro hz
        have hm := sub hz
        rw [h.sites] at hm
        obtain ⟨e,he,rfl⟩ := mem_image.mp hm
        exact ⟨⟨e,he⟩,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
      rintro ⟨x,hx,rfl⟩
      exact (mem_filter.mp hx).2
    have cl : H.IsClique (T : Set X) := by
      intro x hx y hy he
      exact (h.conflict x.property y.property).mp
        (hq (mem_filter.mp hx).2 (mem_filter.mp hy).2 (inj.ne he))
    obtain ⟨s,t⟩ := active_profile hr a hn hp T cl
    have p := weight_67_42 (fun z => H.degree z) T (fun z _ => hd z) s t
    rw [eq,sum_image inj.injOn]
    simpa only [l,H,X,h.conflictDegree] using p.1.trans p.2.le
  obtain ⟨z,hz,hout⟩ := not_subset.mp sub
  have small : Q ⊆ {z} := by
    intro x hx
    by_contra he
    exact hout (hq hz hx (Ne.symm (mt mem_singleton.mpr he))).1
  have size := card_le_card small
  rw [card_singleton] at size
  have p := weight_67_42 (fun z => b.conflict.degree z) Q (fun z _ => d z) (by omega)
    ((card_filter_le _ _).trans (by omega))
  exact p.1.trans p.2.le

end ErdosNesetrilDelta4.RAM.Board.Represents
