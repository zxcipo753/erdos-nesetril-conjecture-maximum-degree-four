module

public import ErdosNesetrilDelta4.FiniteCore

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {Q : Finset G.edgeSet} {e f : G.edgeSet}

/-- The two sites live in the final host. The partial graph supplies the joins. -/
def Met (F : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  ∃ x ∈ e.val, ∃ y ∈ f.val, x = y ∨ F.Adj x y

def Solved (F : SimpleGraph V) (Q : Finset G.edgeSet) : Prop :=
  ∀ e ∈ Q, ∀ f ∈ Q, e ≠ f → Met F e f

def redOnly (Q : Finset G.edgeSet) : SimpleGraph V where
  Adj := Mark Q
  symm := ⟨fun _ _ h => h.rev⟩
  loopless := ⟨fun _ h => h.adj.ne rfl⟩

lemma red_sub (Q : Finset G.edgeSet) : redOnly Q ≤ G := fun _ _ h => h.adj

lemma Met.mono {K : SimpleGraph V} (h : Met F e f) (hk : F ≤ K) : Met K e f := by
  obtain ⟨x,hx,y,hy,ha⟩ := h
  exact ⟨x,hx,y,hy,ha.imp_right fun h => hk h⟩

lemma add_join (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet))
    (he : e ∈ Q) (hf : f ∈ Q) (hne : e ≠ f)
    (hs : F ≤ G) (hu : ¬Met F e f) :
    ∃ x ∈ e.val, ∃ y ∈ f.val, ∃ hn : x ≠ y, ¬ F.Adj x y ∧
      addLink F x y hn ≤ G ∧ Met (addLink F x y hn) e f := by
  obtain ⟨_,x,hx,y,hy,ha⟩ := hq he hf hne
  have hn : x ≠ y := fun h => hu ⟨x,hx,y,hy,.inl h⟩
  have hxy := ha.resolve_left hn
  refine ⟨x,hx,y,hy,hn,fun h => hu ⟨x,hx,y,hy,.inr h⟩,?_,
    x,hx,y,hy,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
  intro a b hab
  rcases hab with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hs h
  · exact hxy
  · exact hxy.symm

noncomputable def unmet (F : SimpleGraph V) (Q : Finset G.edgeSet) (e : G.edgeSet) :=
  Q.filter fun f => e ≠ f ∧ ¬Met F e f

noncomputable def outstanding (F : SimpleGraph V) (Q : Finset G.edgeSet) :=
  (Q ×ˢ Q).filter fun p => p.1 ≠ p.2 ∧ ¬Met F p.1 p.2

lemma join_progress {K : SimpleGraph V} (hle : F ≤ K)
    (he : e ∈ Q) (hf : f ∈ Q) (hn : e ≠ f) (hu : ¬Met F e f) (hk : Met K e f) :
    (outstanding K Q).card < (outstanding F Q).card := by
  apply card_lt_card
  have sub : outstanding K Q ⊆ outstanding F Q := by
    intro p hp
    obtain ⟨hm,hne,hnot⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hm,hne,fun h => hnot (h.mono hle)⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨(e,f),mem_filter.mpr
    ⟨mem_product.mpr ⟨he,hf⟩,hn,hu⟩,fun h => (mem_filter.mp h).2.2 hk⟩

/-- A completion trace records the selected unsatisfied pairs and the endpoint
choices. Every intermediate graph is contained in the realization. -/
inductive Completion (Q : Finset G.edgeSet) : SimpleGraph V → SimpleGraph V → Prop where
  | done (F : SimpleGraph V) (hs : F ≤ G) (h : Solved F Q) : Completion Q F F
  | join {F K : SimpleGraph V} {e f : G.edgeSet} {x y : V}
      (he : e ∈ Q) (hf : f ∈ Q) (hn : e ≠ f) (hu : ¬ Met F e f)
      (hx : x ∈ e.val) (hy : y ∈ f.val) (hne : x ≠ y) (miss : ¬F.Adj x y)
      (sub : addLink F x y hne ≤ G) (tail : Completion Q (addLink F x y hne) K) :
      Completion Q F K

theorem has_completion (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet))
    (hs : F ≤ G) : ∃ K, Completion Q F K ∧ F ≤ K ∧ K ≤ G ∧ Solved K Q := by
  generalize hr : (outstanding F Q).card = r
  induction r using Nat.strongRecOn generalizing F with
  | ind r ih =>
    by_cases h : Solved F Q
    · exact ⟨F,.done F hs h,le_refl _,hs,h⟩
    unfold Solved at h
    push Not at h
    obtain ⟨e,he,f,hf,hn,hu⟩ := h
    obtain ⟨x,hx,y,hy,hne,hmiss,hsub,hm⟩ := add_join hq he hf hn hs hu
    have lt := join_progress (addLink_le hne) he hf hn hu hm
    rw [hr] at lt
    obtain ⟨K,hK,hF,hG,hsolved⟩ := ih _ lt hsub rfl
    exact ⟨K,.join he hf hn hu hx hy hne hmiss hsub hK,(addLink_le hne).trans hF,hG,hsolved⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel F.Adj]

/-- Any legal completion of a partial graph must have enough unused incidences.
This is the contrapositive of the two-per-incidence pruning rule. -/
lemma capacity (h : ∀ z, G.degree z ≤ 4)
    (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet))
    (red : ∀ z, (incident Q z).card ≤ 2) (hs : F ≤ G)
    {a b : V} {hab : G.Adj a b} (he : site hab ∈ Q) :
    (unmet F Q (site hab)).card ≤ 2 * (8 - F.degree a - F.degree b) := by
  let D := fun x => G.neighborFinset x \ F.neighborFinset x
  have slots (x : V) : (D x).card + F.degree x ≤ 4 := by
    have sub : F.neighborFinset x ⊆ G.neighborFinset x := by
      intro y hy
      rw [mem_neighborFinset] at hy ⊢
      exact hs hy
    have hi := card_sdiff_add_card_eq_card sub
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hi
    exact hi.le.trans (h x)
  have reach : unmet F Q (site hab) ⊆ (D a ∪ D b).biUnion (incident Q) := by
    intro g hg
    simp only [unmet, mem_filter] at hg
    obtain ⟨hg, hne, hu⟩ := hg
    obtain ⟨_,x,hx,y,hy,ha⟩ := hq he hg hne
    have n : x ≠ y := fun heq => hu ⟨x,hx,y,hy,.inl heq⟩
    have nf : ¬ F.Adj x y := fun hxy => hu ⟨x,hx,y,hy,.inr hxy⟩
    have hd : y ∈ D x := mem_sdiff.mpr
      ⟨(G.mem_neighborFinset _ _).mpr (ha.resolve_left n),
        fun h' => nf ((F.mem_neighborFinset _ _).mp h')⟩
    refine mem_biUnion.mpr ⟨y,?_,mem_incident.mpr ⟨hg,hy⟩⟩
    rcases site_mem.mp hx with rfl|rfl
    · exact mem_union_left _ hd
    · exact mem_union_right _ hd
  have hu := card_union_le (D a) (D b)
  have ha := slots a
  have hb := slots b
  have hc := card_biUnion_le_card_mul (D a ∪ D b) (incident Q) 2 (fun z _ => red z)
  exact ((card_le_card reach).trans hc).trans (by omega)

end ErdosNesetrilDelta4.Appendix
