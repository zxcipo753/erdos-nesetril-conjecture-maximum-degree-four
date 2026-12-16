module

public import ErdosNesetrilDelta4.Conflict
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} {D : SimpleGraph W} {A B C U : Finset W} {x y : W}

/-- Closure under a single edge, relative to an ambient vertex set. -/
def ClosedIn (D : SimpleGraph W) (U : Finset W) (P : W → Prop) : Prop :=
  ∀ ⦃a⦄, a ∈ U → P a → ∀ ⦃b⦄, b ∈ U → D.Adj a b → P b

/-- The edge-induction characterization of connectivity on a nonempty set. -/
structure Linked (D : SimpleGraph W) (C : Finset W) : Prop where
  ne : C.Nonempty
  propagate : ∀ {P : W → Prop}, ClosedIn D C P →
    ∀ ⦃x⦄, x ∈ C → P x → ∀ ⦃y⦄, y ∈ C → P y

structure Piece (D : SimpleGraph W) (U C : Finset W) : Prop extends Linked D C where
  sub : C ⊆ U
  closed : ClosedIn D U (· ∈ C)

noncomputable def pieces (D : SimpleGraph W) (U : Finset W) : Finset (Finset W) :=
  U.powerset.filter (Piece D U)

lemma mem_pieces : C ∈ pieces D U ↔ Piece D U C :=
  mem_filter.trans (and_iff_right_of_imp fun h => mem_powerset.mpr h.sub)

noncomputable def pieceAt (D : SimpleGraph W) (U : Finset W) (x : W) : Finset W :=
  U.filter fun y => ∀ P : W → Prop, ClosedIn D U P → P x → P y

lemma mem_pieceAt (hx : x ∈ U) : x ∈ pieceAt D U x :=
  mem_filter.mpr ⟨hx,fun _ _ h => h⟩

lemma pieceAt_piece (D : SimpleGraph W) (hx : x ∈ U) :
    Piece D U (pieceAt D U x) := by
  let A := pieceAt D U x
  have hs : A ⊆ U := filter_subset _ _
  have hcl : ClosedIn D U (· ∈ A) := by
    intro a ha ha' b hb hab
    refine mem_filter.mpr ⟨hb,?_⟩
    exact fun P hP h => hP ha ((mem_filter.mp ha').2 P hP h) hb hab
  refine ⟨⟨⟨x,mem_pieceAt hx⟩,?_⟩,hs,hcl⟩
  intro P hp a ha hpa b hb
  have hpx : P x := by
    by_contra hn
    have hneg : ClosedIn D U (fun z => z ∈ A ∧ ¬P z) := by
      intro i hi h j hj hij
      have hj' := hcl hi h.1 hj hij
      exact ⟨hj',fun k => h.2 (hp hj' k h.1 hij.symm)⟩
    exact ((mem_filter.mp ha).2 _ hneg ⟨mem_pieceAt hx,hn⟩).2 hpa
  have hpos : ClosedIn D U (fun z => z ∈ A ∧ P z) := by
    intro i hi h j hj hij
    have hj' := hcl hi h.1 hj hij
    exact ⟨hj',hp h.1 h.2 hj' hij⟩
  exact ((mem_filter.mp hb).2 _ hpos ⟨mem_pieceAt hx,hpx⟩).2

lemma Linked.into (ha : Linked D A) (h : A ⊆ U) (hb : Piece D U B)
    (hx : x ∈ A) (hx' : x ∈ B) : A ⊆ B :=
  fun _ hy => ha.propagate (P := (· ∈ B))
    (fun _ hi hbi _ hj hij => hb.closed (h hi) hbi (h hj) hij) hx hx' hy

lemma Piece.same (ha : Piece D U A) (hb : Piece D U B) (hx : x ∈ A) (hx' : x ∈ B) :
    A = B :=
  Subset.antisymm (ha.toLinked.into ha.sub hb hx hx') (hb.toLinked.into hb.sub ha hx' hx)

lemma Piece.restrict (ha : Piece D U A) (hs : A ⊆ B) (hb : B ⊆ U) : Piece D B A :=
  ⟨ha.toLinked,hs,fun _ hx h _ hy hxy => ha.closed (hb hx) h (hb hy) hxy⟩

lemma Piece.inside (ha : Piece D U A) (hb : Piece D A B) : Piece D U B := by
  refine ⟨hb.toLinked, Subset.trans hb.sub ha.sub, ?_⟩
  intro x hx h y hy hxy
  exact hb.closed (hb.sub h) h (ha.closed hx (hb.sub h) hy hxy) hxy

lemma Piece.contacts_eq (ha : Piece D U A) (hx : x ∈ A) :
    contacts D U x = contacts D A x := by
  ext y
  rw [mem_contacts,mem_contacts]
  exact ⟨fun h => ⟨ha.closed (ha.sub hx) hx h.1 h.2,h.2⟩,fun h => ⟨ha.sub h.1,h.2⟩⟩

lemma pieces_disjoint (D : SimpleGraph W) (U : Finset W) :
    (pieces D U : Set (Finset W)).PairwiseDisjoint id := by
  intro A hA B hB ne
  exact disjoint_left.mpr fun _ ha hb => ne ((mem_pieces.mp hA).same (mem_pieces.mp hB) ha hb)

lemma pieces_cover (D : SimpleGraph W) (U : Finset W) :
    (pieces D U).biUnion id = U := by
  ext x
  rw [mem_biUnion]
  exact ⟨fun ⟨_,hp,h⟩ => (mem_pieces.mp hp).sub h,
    fun h => ⟨_,mem_pieces.mpr (pieceAt_piece D h),mem_pieceAt h⟩⟩

lemma sum_pieces (D : SimpleGraph W) (U : Finset W) (g : W → ℕ) :
    (∑ x ∈ U, g x) = ∑ C ∈ pieces D U, ∑ x ∈ C, g x := by
  simpa only [pieces_cover, id_eq] using sum_biUnion (f := g) (pieces_disjoint D U)

lemma card_pieces_sum (D : SimpleGraph W) (U : Finset W) :
    (∑ C ∈ pieces D U, C.card) = U.card := by
  simpa only [pieces_cover,id_eq] using (card_biUnion (pieces_disjoint D U)).symm

lemma Linked.only (hc : Linked D C) : pieces D C = {C} := by
  have h : Piece D C C := ⟨hc,Subset.rfl,fun _ _ _ _ hy _ => hy⟩
  ext A
  rw [mem_pieces,mem_singleton]
  constructor
  · intro ha
    obtain ⟨x,hx⟩ := ha.ne
    exact ha.same h hx (ha.sub hx)
  · rintro rfl
    exact h

/-- Two regions with no common vertex or edge. -/
def Apart (D : SimpleGraph W) (A B : Finset W) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x ≠ y ∧ ¬D.Adj x y

lemma Apart.symm (h : Apart D A B) : Apart D B A :=
  fun _ hx _ hy => ⟨(h hy hx).1.symm,fun ha => (h hy hx).2 ha.symm⟩

lemma Apart.disjoint (h : Apart D A B) : Disjoint A B :=
  disjoint_left.mpr fun _ hx hy => (h hx hy).1 rfl

variable [DecidableEq W]

lemma Piece.apart (ha : Piece D U A) : Apart D A (U \ A) := by
  intro i hi j hj
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hj
  exact ⟨fun e => hn (e ▸ hi),fun h => hn (ha.closed (ha.sub hi) hi hu h)⟩

lemma Apart.lift (h : Apart D A B) (hc : Piece D A C) : Piece D (A ∪ B) C := by
  refine ⟨hc.toLinked,Subset.trans hc.sub subset_union_left,?_⟩
  intro i _ hi j hj hij
  have hj' := (mem_union.mp hj).resolve_right (fun hb => (h (hc.sub hi) hb).2 hij)
  exact hc.closed (hc.sub hi) hi hj' hij

lemma Apart.pieces_union (h : Apart D A B) :
    pieces D (A ∪ B) = pieces D A ∪ pieces D B := by
  ext P
  rw [mem_union,mem_pieces,mem_pieces,mem_pieces]
  have rev (C : Finset W) (hc : Piece D B C) : Piece D (A ∪ B) C := by
    rw [union_comm]
    exact h.symm.lift hc
  constructor
  · intro hp
    obtain ⟨x,hx⟩ := hp.ne
    rcases mem_union.mp (hp.sub hx) with ha | hb
    · have ha' := pieceAt_piece D ha
      exact .inl ((hp.same (h.lift ha') hx (mem_pieceAt ha)).symm ▸ ha')
    · have hb' := pieceAt_piece D hb
      exact .inr ((hp.same (rev _ hb') hx (mem_pieceAt hb)).symm ▸ hb')
  · exact fun k => k.elim h.lift (rev P)

omit [DecidableEq W] in
lemma Apart.pieces_disjoint (h : Apart D A B) : Disjoint (pieces D A) (pieces D B) := by
  apply Finset.disjoint_left.mpr
  intro P ha hb
  obtain ⟨x,hx⟩ := (mem_pieces.mp ha).ne
  exact (h ((mem_pieces.mp ha).sub hx) ((mem_pieces.mp hb).sub hx)).1 rfl

end ErdosNesetrilDelta4
