module

public import ErdosNesetrilDelta4.RAMParity

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset SimpleGraph
open scoped Classical

variable {W : Input → Type*} {D : Domain W}
  {x : ∀ w, W w} {S T : ∀ w, Finset (W w)} {H : ∀ w, SimpleGraph (W w)}

lemma SetOf.contactsQ (h : D.SetOf S) (g : D.Edges H) (hx : D.Value x) :
    D.SetOf (fun w => contacts (H w) (S w) (x w)) :=
  fun i hi => ((h _ hi).both (g _ hx i hi)).congr fun _ => mem_contacts.symm

variable [∀ w, Fintype (W w)]

lemma size_eq (D : Domain W) (w : Input) : Fintype.card (W w) = D.width w := by
  let f : W w ≃ Fin (D.width w) :=
    ⟨fun x => ⟨_,D.lt w x⟩,fun i => D.get w i,D.roundtrip w,
      fun i => Fin.ext (D.index w i i.isLt)⟩
  exact (Fintype.card_congr f).trans (Fintype.card_fin _)

lemma SetOf.edges (h : D.SetOf S) (g : D.Edges H)
    (sz : ∀ w, D.width w * D.width w ≤ w.N) :
    Easy (fun w => edgesIn (H w) (S w)) := by
  let F := fun w i => if i ∈ S w then (contacts (H w) (S w) i).card else 0
  have eq (w : Input) : (∑ i, F w i) = volume (H w) (S w) := by
    simp only [F,← sum_filter,filter_mem_eq_inter,univ_inter,volume]
  have bound (w : Input) : (∑ i, F w i) ≤ w.N := by
    have hi (i : W w) (_ : i ∈ univ) : F w i ≤ D.width w := by
      unfold F
      split
      · exact D.card_le _ _
      exact Nat.zero_le _
    have ht := sum_le_sum hi
    rw [sum_const,smul_eq_mul,card_univ,D.size_eq] at ht
    exact ht.trans (sz w)
  have he := D.sum (F := F) (fun i hi =>
    (h _ hi).choose (D.card (h.contactsQ g hi)) (Easy.const 0)) bound
  exact (he.half (fun w => (Nat.div_le_self _ _).trans (bound w))).congr
    fun w => congrArg (· / 2) (eq w)

variable [∀ w, LinearOrder (W w)] [∀ w, DecidableRel (H w).Adj]

structure Ready (D : Domain W) (H : ∀ w, SimpleGraph (W w)) : Prop where
  order : D.Ordered
  graph : D.Edges H
  space : ∀ w, 32 * (D.width w + 1)^2 ≤ w.N

omit [∀ w, Fintype (W w)] [∀ w, DecidableRel (H w).Adj] in
lemma Ready.square (h : D.Ready H) (w : Input) : D.width w * D.width w ≤ w.N := by
  have hh := h.space w
  nlinarith

omit [∀ w, Fintype (W w)] [∀ w, DecidableRel (H w).Adj] in
lemma Ready.twice (h : D.Ready H) (w : Input) : 2 * D.width w ≤ w.N := by
  have hh := h.space w
  nlinarith

noncomputable def reps {α : Type*} [LinearOrder α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (B : Finset α) :=
  B.filter fun z => Search.pivot G B z = z ∧ EvenTreeSize G (Search.flood G B z)

/-- Count a component exactly once, at its least vertex. -/
lemma rep_card {α : Type*} [LinearOrder α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (B : Finset α) : (reps G B).card = bonus G B := by
  have hp (z : α) (hz : z ∈ B) :
      Search.pivot G B z = (pieceAt G B z).min' (pieceAt_piece G hz).ne := by
    have he : (Search.flood G B z).Nonempty := by
      rw [Search.flood_exact G hz]
      exact (pieceAt_piece G hz).ne
    simp only [Search.pivot,dite_eq_left he]
    exact le_antisymm
      (min'_le _ _ (by rw [Search.flood_exact G hz]; exact min'_mem _ _))
      (min'_le _ _ (by rw [← Search.flood_exact G hz]; exact min'_mem _ _))
  unfold bonus
  apply card_bij (fun z _ => pieceAt G B z)
  · intro z hz
    obtain ⟨hz,_,ht⟩ := mem_filter.mp hz
    rw [Search.flood_exact G hz] at ht
    exact mem_filter.mpr ⟨mem_pieces.mpr (pieceAt_piece G hz),ht⟩
  · intro z hz y hy eq
    obtain ⟨hz,hz',_⟩ := mem_filter.mp hz
    obtain ⟨hy,hy',_⟩ := mem_filter.mp hy
    rw [hp z hz] at hz'
    rw [hp y hy] at hy'
    apply le_antisymm
    · rw [← hz']
      exact min'_le _ _ (eq.symm ▸ mem_pieceAt hy)
    rw [← hy']
    exact min'_le _ _ (eq ▸ mem_pieceAt hz)
  intro P hP
  obtain ⟨hP,hb⟩ := mem_filter.mp hP
  have part := mem_pieces.mp hP
  let z := P.min' part.ne
  have hz : z ∈ P := min'_mem _ _
  have h := part.sub hz
  have eq := (pieceAt_piece G h).same part (mem_pieceAt h) hz
  refine ⟨z,mem_filter.mpr ⟨h,?_,?_⟩,eq⟩
  · rw [hp _ h]
    exact le_antisymm (min'_le _ _ (mem_pieceAt h))
      (min'_le _ _ (by rw [← eq]; exact min'_mem _ _))
  rwa [Search.flood_exact G h,eq]

lemma Ready.bonusQ (hr : D.Ready H) (h : D.SetOf S) :
    Easy (fun w => bonus (H w) (S w)) := by
  refine (D.card (S := fun w => reps (H w) (S w)) ?_).congr fun w => rep_card _ _
  intro x hx
  have a := h.flood hr.graph hx
  have pivot : D.Value (fun w => Search.pivot (H w) (S w) (x w)) :=
    a.minimum hr.order hx
  have c := D.card a
  have t := c.half fun w => (Nat.div_le_self _ _).trans
    ((D.card_le w _).trans (D.bound w))
  have eq := ((a.edges hr.graph hr.square).add (Easy.const 1)).eq c
  refine ((h _ hx).both ((D.eq pivot hx).both ((((Easy.const 2).mul t).eq c).both eq))).congr ?_
  intro w
  simp only [reps,mem_filter,EvenTreeSize,Nat.even_iff]
  have he (n : ℕ) : 2 * (n/2) = n ↔ n % 2 = 0 := by omega
  simp only [he]

lemma Ready.pieceQ (hr : D.Ready H) (h : D.SetOf S) (g : D.SetOf T) :
    Test (fun w => Piece (H w) (S w) (T w)) := by
  have hp := D.existsQ (P := fun w z => z ∈ S w ∧ Search.flood (H w) (S w) z = T w)
    (fun z hz => (h _ hz).both ((h.flood hr.graph hz).eq g))
  refine hp.congr ?_
  intro w
  rw [← mem_pieces,← Search.components_exact,Search.components,mem_image]

lemma Ready.tightQ (hr : D.Ready H) (h : D.SetOf S) (g : D.SetOf T) (hx : D.Value x) :
    Test (fun w => Tight (H w) (x w) (S w) (T w)) := by
  have c := h.contactsQ hr.graph hx
  refine ((hr.pieceQ h g).both (((g.contactsQ hr.graph hx).eq c).both
    ((D.card c).eq (.const 2)))).congr ?_
  exact fun _ => ⟨fun k => ⟨k.1,k.2.1,k.2.2⟩,fun k => ⟨k.part,k.both,k.two⟩⟩

end ErdosNesetrilDelta4.RAM.Domain
