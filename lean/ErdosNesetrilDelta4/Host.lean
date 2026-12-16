module

public import ErdosNesetrilDelta4.Triangles
public import ErdosNesetrilDelta4.Squares

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

def Strong20 (G : SimpleGraph V) : Prop :=
  Nonempty ((conflictGraph G).Coloring Palette)

lemma restrict_host {F : SimpleGraph V} (h : G ≤ F) (hc : Strong20 F) : Strong20 G := by
  obtain ⟨c⟩ := hc
  let f := fun e : G.edgeSet => (⟨e.val,edgeSet_mono h e.property⟩ : F.edgeSet)
  refine ⟨Coloring.mk (fun e => c (f e)) ?_⟩
  rintro e g ⟨hne,x,hx,y,hy,ha⟩
  apply c.valid
  exact ⟨fun eq => hne (Subtype.ext (congrArg (fun x : F.edgeSet => x.val) eq)),x,hx,y,hy,
    ha.imp_right (fun k => h k)⟩

/-- Color the retained sites using a graph on the surviving vertices.
The supergraph allows for the extra edge of the three-row reduction. -/
theorem lift_exterior {S : Finset V} {F : SimpleGraph (S : Set V)}
    (hs : G.induce (S : Set V) ≤ F) (hc : Strong20 F)
    (J : V → V → Prop) (hj : ∀ x y : (S : Set V), J x.val y.val → F.Adj x y)
    (U : Finset G.edgeSet) (hu : ∀ e ∈ U, ∀ z ∈ e.val, z ∈ S) :
    ∃ d : G.edgeSet → Palette, ∀ e ∈ U, ∀ g ∈ U, e ≠ g →
      ∀ x ∈ e.val, ∀ y ∈ g.val, (x = y ∨ G.Adj x y ∨ J x y) → d e ≠ d g := by
  obtain ⟨c⟩ := hc
  have lift (e : G.edgeSet) (he : e ∈ U) :
      ∃ f : F.edgeSet, Sym2.map Subtype.val f.val = e.val := by
    obtain ⟨x,y,hxy,rfl⟩ := site_cases e
    let a : (S : Set V) := ⟨x,hu _ he _ (Sym2.mem_mk_left _ _)⟩
    let b : (S : Set V) := ⟨y,hu _ he _ (Sym2.mem_mk_right _ _)⟩
    have hab : F.Adj a b := hs (show (G.induce (S : Set V)).Adj a b from hxy)
    exact ⟨site hab,rfl⟩
  let f := fun e he => (lift e he).choose
  let d := fun e => if he : e ∈ U then c (f e he) else 0
  refine ⟨d,?_⟩
  intro e he g hg hne x hx y hy ha
  have he' : Sym2.map Subtype.val (f e he).val = e.val := (lift _ he).choose_spec
  have hg' : Sym2.map Subtype.val (f g hg).val = g.val := (lift _ hg).choose_spec
  unfold d
  rw [dite_eq_left he,dite_eq_left hg]
  apply c.valid
  have hne' : f e he ≠ f g hg := by
    intro eq
    apply hne
    apply Subtype.ext
    rw [← he',← hg',eq]
  rw [← he',Sym2.mem_map] at hx
  rw [← hg',Sym2.mem_map] at hy
  obtain ⟨a,ha',rfl⟩ := hx
  obtain ⟨b,hb',rfl⟩ := hy
  refine ⟨hne',a,ha',b,hb',?_⟩
  rcases ha with h|h|h
  · exact .inl (Subtype.ext h)
  · exact .inr (hs (show (G.induce (S : Set V)).Adj a b from h))
  · exact .inr (hj a b h)

theorem induced_exterior {S : Finset V} {F : SimpleGraph (S : Set V)}
    (hs : G.induce (S : Set V) ≤ F) (hc : Strong20 F)
    (U : Finset G.edgeSet) (hu : ∀ e ∈ U, ∀ z ∈ e.val, z ∈ S) :
    ∃ d : G.edgeSet → Palette, ProperOn (conflictGraph G) U d := by
  obtain ⟨d,hd⟩ := lift_exterior hs hc (fun _ _ => False) (fun _ _ h => h.elim) U hu
  refine ⟨d,?_⟩
  rintro e he g hg ⟨hne,x,hx,y,hy,ha⟩
  exact hd e he g hg hne x hx y hy (ha.imp_right Or.inl)

def addLink (G : SimpleGraph V) (a b : V) (hne : a ≠ b) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  symm := ⟨by
    intro x y h
    rcases h with h | h | h
    · exact .inl h.symm
    · exact .inr (.inr h.symm)
    · exact .inr (.inl h.symm)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | h | h
    · exact G.irrefl h
    · exact hne (h.1.symm.trans h.2)
    · exact hne (h.2.symm.trans h.1)⟩

lemma addLink_le {a b : V} (hne : a ≠ b) : G ≤ addLink G a b hne :=
  fun _ _ h => .inl h

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The order is minimized before the number of edges is maximized. -/
structure MinimalHost (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  four : ∀ v, G.degree v ≤ 4
  bad : ¬ Strong20 G
  smaller : ∀ {W : Type u} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
    (∀ w, F.degree w ≤ 4) →
    (Fintype.card W < Fintype.card V ∨
      (Fintype.card W = Fintype.card V ∧ G.edgeFinset.card < F.edgeFinset.card)) → Strong20 F

lemma addLink_bound {a b : V} (hne : a ≠ b) (h : ∀ v, G.degree v ≤ 4)
    (ha : G.degree a ≤ 3) (hb : G.degree b ≤ 3) [DecidableRel (addLink G a b hne).Adj] :
    ∀ z, (addLink G a b hne).degree z ≤ 4 := by
  intro z
  let F := addLink G a b hne
  have hf (w : V) (hw : w ∈ F.neighborFinset z) :
      w ∈ G.neighborFinset z ∨ (z = a ∧ w = b) ∨ (z = b ∧ w = a) := by
    rw [mem_neighborFinset]
    exact (F.mem_neighborFinset _ _).mp hw
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hz : z = a
  · subst z
    have hs : F.neighborFinset a ⊆ insert b (G.neighborFinset a) := by
      intro w hw
      rw [mem_insert]
      have := hf w hw
      grind
    have hle := (card_le_card hs).trans (card_insert_le _ _)
    simp only [card_neighborFinset_eq_degree] at hle
    exact hle.trans (by omega)
  by_cases hz' : z = b
  · subst z
    have hs : F.neighborFinset b ⊆ insert a (G.neighborFinset b) := by
      intro w hw
      rw [mem_insert]
      have := hf w hw
      grind
    have hle := (card_le_card hs).trans (card_insert_le _ _)
    simp only [card_neighborFinset_eq_degree] at hle
    exact hle.trans (by omega)
  · have hs : F.neighborFinset z ⊆ G.neighborFinset z := by
      intro w hw
      exact (hf w hw).resolve_right (by grind)
    exact (card_le_card hs).trans (h z)

lemma MinimalHost.low_adjacent (m : MinimalHost G) {a b : V} (hne : a ≠ b)
    (ha : G.degree a ≤ 3) (hb : G.degree b ≤ 3) : G.Adj a b := by
  by_contra hn
  let F := addLink G a b hne
  have hle : G ≤ F := addLink_le hne
  have he : G.edgeFinset ⊂ F.edgeFinset := by
    refine (ssubset_iff_of_subset (edgeFinset_subset_edgeFinset.mpr hle)).mpr ?_
    have hf : F.Adj a b := .inr (.inl ⟨rfl,rfl⟩)
    exact ⟨s(a,b),SimpleGraph.mem_edgeFinset.mpr hf,fun h => hn (SimpleGraph.mem_edgeFinset.mp h)⟩
  exact m.bad (restrict_host hle
    (m.smaller F (addLink_bound hne m.four ha hb) (.inr ⟨rfl,card_lt_card he⟩)))

lemma MinimalHost.delete (m : MinimalHost G) (S : Finset V) (hs : S.card < Fintype.card V) :
    Strong20 (G.induce (S : Set V)) := by
  apply m.smaller
  · intro z
    rw [contacts_degree_induce]
    exact (contacts_le_degree G _ _).trans (m.four _)
  · exact .inl (by simpa using hs)

end ErdosNesetrilDelta4
