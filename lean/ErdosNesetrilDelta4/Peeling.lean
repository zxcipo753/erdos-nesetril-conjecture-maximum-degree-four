module

public import ErdosNesetrilDelta4.Transport

@[expose] public section

namespace ErdosNesetrilDelta4.Construct

open Finset SimpleGraph

universe u

variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset G.edgeSet}

/-- Each nonterminal case requests precisely one smaller instance.
The proof attached to a peel justifies exhaustive search on the removed sites. -/
inductive Step (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset G.edgeSet) : Type u where
  | peel (R : Finset G.edgeSet) (lt : R ⊂ U) (small : (U \ R).card ≤ 16)
      (extend : ∀ c : G.edgeSet → Palette, ProperOn (conflictGraph G) R c →
        ∃ d, ProperOn (conflictGraph G) U d ∧ ∀ e ∈ R, d e = c e)
  | remove (S : Finset V) (small : S.card < Fintype.card V)
      (survives : ∀ e ∈ U, ∀ x ∈ e.val, x ∈ S)
  | join (a b : V) (ne : a ≠ b) (missing : ¬ G.Adj a b)
      (la : G.degree a ≤ 3) (lb : G.degree b ≤ 3)
  | hubs (p : Hub.Frame G)
  | stop (reg : ∀ v, G.degree v = 4) (act : Active G U)
      (hn : NoHubs G) (hp : NoPatch G)

def discard (T : Finset G.edgeSet) (hm : ∃ e ∈ U, e ∈ T) (hb : T.card ≤ 16)
    (he : ∀ c : G.edgeSet → Palette, ProperOn (conflictGraph G) (U \ T) c →
      ∃ d, ProperOn (conflictGraph G) ((U \ T) ∪ T) d ∧ ∀ e ∈ U \ T, d e = c e) :
    Step G U :=
  .peel (U \ T) (by
    obtain ⟨e,hu,ht⟩ := hm
    exact (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨e,hu,fun h => (mem_sdiff.mp h).2 ht⟩) (by
    refine (card_le_card ?_).trans hb
    intro e h
    obtain ⟨hu,hn⟩ := mem_sdiff.mp h
    by_contra ht
    exact hn (mem_sdiff.mpr ⟨hu,ht⟩)) (by
    intro c hc
    obtain ⟨d,hd,hkeep⟩ := he c hc
    refine ⟨d,hd.mono ?_,hkeep⟩
    intro e hu
    by_cases ht : e ∈ T
    · exact mem_union_right _ ht
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,ht⟩))

def Low (U : Finset G.edgeSet) (e : G.edgeSet) : Prop :=
  e ∈ U ∧ (Search.neighbors (conflictGraph G) U e).card < 20

instance (U : Finset G.edgeSet) (e : G.edgeSet) : Decidable (Low U e) := by
  unfold Low
  infer_instance

def lowStep {e : G.edgeSet} (h : Low U e) : Step G U :=
  .peel (U.erase e) (erase_ssubset h.1) (by
    have hs : U \ U.erase e ⊆ {e} := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact mem_singleton.mpr (by
        by_contra hne
        exact hn (mem_erase.mpr ⟨hne,hx⟩))
    exact (card_le_card hs).trans (by rw [card_singleton]; decide)) (by
    intro c hc
    have hl := h.2
    rw [Search.neighbors_exact] at hl
    have hd := (card_le_card (contacts_mono (conflictGraph G) (erase_subset e U) e)).trans_lt hl
    have hh := hc.greedy (notMem_erase _ _) hd
    rw [insert_erase h.1] at hh
    exact hh)

def Triangle (U : Finset G.edgeSet) (p : Fin 3 → V) : Prop :=
  G.Adj (p 0) (p 1) ∧ G.Adj (p 0) (p 2) ∧ G.Adj (p 1) (p 2) ∧
    ∃ e ∈ U, e.val = s(p 0,p 1)

instance (U : Finset G.edgeSet) (p : Fin 3 → V) : Decidable (Triangle U p) := by
  unfold Triangle
  infer_instance

def triangleStep (h : ∀ v, G.degree v ≤ 4) {p : Fin 3 → V} (hp : Triangle U p) : Step G U :=
  let T := ({site hp.1,site hp.2.1,site hp.2.2.1} : Finset G.edgeSet)
  discard T (by
    obtain ⟨e,he,heq⟩ := hp.2.2.2
    exact ⟨e,he,mem_insert.mpr (Or.inl (Subtype.ext heq))⟩) (by
    have h₁ := card_insert_le (site hp.1) ({site hp.2.1,site hp.2.2.1} : Finset G.edgeSet)
    have h₂ := card_insert_le (site hp.2.1) ({site hp.2.2.1} : Finset G.edgeSet)
    rw [card_singleton] at h₂
    unfold T
    omega) (fun _ hc => restore_triangle h hp.1 hp.2.1 hp.2.2.1 hc disjoint_sdiff)

def Free (U : Finset G.edgeSet) (x : V) : Prop := ∀ e ∈ U, x ∉ e.val

instance (U : Finset G.edgeSet) (x : V) : Decidable (Free U x) := by
  unfold Free
  infer_instance

def freeStep {x : V} (hf : Free U x) : Step G U :=
  .remove (univ.erase x) (card_erase_lt_of_mem (mem_univ x))
    (fun e he _ hz => mem_erase.mpr ⟨fun eq => hf e he (eq ▸ hz),mem_univ _⟩)

lemma now_active (hl : ¬ ∃ e, Low U e) (ht : ¬ ∃ p, Triangle U p)
    (hf : ¬ ∃ x, Free U x) : Active G U := by
  refine ⟨?_,?_,?_⟩
  · intro e he h
    obtain ⟨a,b,hab,rfl⟩ := site_cases e
    obtain ⟨c,hac,hbc⟩ := triangular_iff.mp h
    exact ht ⟨![a,b,c],hab,hac,hbc,site hab,he,rfl⟩
  · intro e he
    rw [← Search.neighbors_exact]
    exact le_of_not_gt fun h => hl ⟨e,he,h⟩
  · intro v
    by_contra hn
    exact hf ⟨v,fun e he hm => hn ⟨e,he,hm⟩⟩

end ErdosNesetrilDelta4.Construct
