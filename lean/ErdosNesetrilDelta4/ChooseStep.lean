module

public import ErdosNesetrilDelta4.Peeling

@[expose] public section

namespace ErdosNesetrilDelta4.Construct

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset G.edgeSet}

def Join (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin 2 → V) : Prop :=
  p 0 ≠ p 1 ∧ ¬G.Adj (p 0) (p 1) ∧ G.degree (p 0) ≤ 3 ∧ G.degree (p 1) ≤ 3

instance (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin 2 → V) : Decidable (Join G p) := by
  unfold Join
  infer_instance

lemma regular (hg : ∀ v, G.degree v ≤ 4) (a : Active G U) (hj : ¬∃ p, Join G p) :
    ∀ v, G.degree v = 4 := by
  intro v
  have h := a.min_degree hg v
  have := hg v
  by_contra hn
  have hv : G.degree v = 3 := by omega
  obtain ⟨w,hw,ho⟩ := G.exists_ne_odd_degree_of_exists_odd_degree v (by rw [hv]; decide)
  rw [Nat.odd_iff] at ho
  have := hg w
  have hlow : G.degree w ≤ 3 := by omega
  have hne : ¬G.Adj v w := by
    intro h'
    have := a.low_neighbors hg hv h'
    omega
  exact hj ⟨![v,w],hw.symm,hne,hv.le,hlow⟩

def Eligible (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin 2 → V) : Prop :=
  p 0 ≠ p 1 ∧ 3 ≤ (G.neighborFinset (p 0) ∩ G.neighborFinset (p 1)).card ∧
    ∀ i j, i ≠ j → 3 ≤ (G.neighborFinset i ∩ G.neighborFinset j).card →
      (G.neighborFinset (p 0) ∩ G.neighborFinset (p 1)).card ≤
        (G.neighborFinset i ∩ G.neighborFinset j).card

instance (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin 2 → V) :
    Decidable (Eligible G p) := by
  unfold Eligible
  infer_instance

lemma no_hubs (h : ¬∃ p, Eligible G p) : NoHubs G := by
  intro a b hn
  by_contra! h3
  let P := fun k : ℕ => ∃ x y : V, x ≠ y ∧ 3 ≤ k ∧
    (G.neighborFinset x ∩ G.neighborFinset y).card = k
  have hex : ∃ k, P k := ⟨_,a,b,hn,h3,rfl⟩
  obtain ⟨x,y,hxy,hl,he⟩ := Nat.find_spec hex
  refine h ⟨![x,y],hxy,he.symm ▸ hl,?_⟩
  intro i j hij hk
  change (G.neighborFinset x ∩ G.neighborFinset y).card ≤ _
  rw [he]
  exact Nat.find_min' hex ⟨i,j,hij,hk,rfl⟩

def PatchTest (U : Finset G.edgeSet) (p : Fin 8 → V) : Prop :=
  Patch.Frame G p ∧ ∃ e ∈ U, ∃ i : Fin 10, e.val = s(p (Patch.row i),p (Patch.col i))

instance (U : Finset G.edgeSet) (p : Fin 8 → V) : Decidable (PatchTest U p) := by
  haveI : Decidable (Patch.Frame G p) := decidable_of_iff
    ((∀ i j, p i = p j → i = j) ∧
      (∀ i j, Patch.linked i j → G.Adj (p i) (p j)) ∧
      ∀ i j, i ≠ 4 → j ≠ 4 → G.Adj (p i) (p j) → Patch.linked i j)
    ⟨fun h => ⟨fun _ _ he => h.1 _ _ he,h.2.1,h.2.2⟩,
      fun h => ⟨fun _ _ he => h.inj he,h.edges,h.exactOnSix⟩⟩
  unfold PatchTest
  infer_instance

lemma no_patch (a : Active G U) (hr : ∀ v, G.degree v = 4) (hn : NoHubs G)
    (ht : ¬∃ p, PatchTest U p) : NoPatch G := by
  intro v i j k hij hik hjk
  obtain ⟨q,hq,hv,star⟩ := Patch.frame_of_links a hr hn hij hik hjk
  obtain ⟨w,hw,he⟩ := a.at_vertex v
  obtain ⟨r,hr'⟩ := star w hw
  apply ht
  refine ⟨q,hq,site hw,he,⟨r.val,by omega⟩,?_⟩
  change s(v,w) = _
  fin_cases r <;> exact congrArg₂ Sym2.mk hv.symm hr'.symm

def patchStep (hg : ∀ v, G.degree v ≤ 4) {p : Fin 8 → V} (hp : PatchTest U p) :
    Step G U :=
  discard hp.1.sites (by
    obtain ⟨e,he,i,hi⟩ := hp.2
    exact ⟨e,he,(show e = hp.1.e i from Subtype.ext hi).symm ▸ hp.1.mem i⟩)
    (hp.1.card.le.trans (by decide))
    (fun _ hc => hp.1.extend hg disjoint_sdiff hc)

/-- The fixed order breaks all ties. Removing a triangle may also temporarily
color a site erased at an earlier step. Only the current target is returned. -/
def chooseStep (hg : ∀ v, G.degree v ≤ 4) (U : Finset G.edgeSet) : Step G U :=
  if hl : ∃ e, Low U e then
    letI := siteOrder G
    lowStep (least (Low U) hl).property
  else if ht : ∃ p, Triangle U p then
    triangleStep hg (table (Triangle U) ht).property
  else if hf : ∃ x, Free U x then
    freeStep (least (Free U) hf).property
  else if hj : ∃ p, Join G p then
    let t := table (Join G) hj
    .join (t.val 0) (t.val 1) t.property.1 t.property.2.1 t.property.2.2.1 t.property.2.2.2
  else
    have a := now_active hl ht hf
    have hr := regular hg a hj
    if hh : ∃ p, Eligible G p then
      let t := table (Eligible G) hh
      .hubs ⟨t.val 0,t.val 1,t.property.1,hr,U,a,t.property.2.1,t.property.2.2⟩
    else if hp : ∃ p, PatchTest U p then
      patchStep hg (table (PatchTest U) hp).property
    else
      .stop hr a (no_hubs hh) (no_patch a hr (no_hubs hh) hp)

end ErdosNesetrilDelta4.Construct
