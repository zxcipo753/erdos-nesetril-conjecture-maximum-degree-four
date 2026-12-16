module

public import ErdosNesetrilDelta4.Transfer

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

abbrev Label (W : Type*) (t : ℕ) := Fin t × Finset W

variable {W : Type*} [DecidableEq W] {t : ℕ} {D : SimpleGraph W}
  {U C A Q P H : Finset W} {x y : W} {i j : Fin t}
  {B : Groups W t} {L : Finset (Label W t)} {T : W → Groups W t}

/-- A position on a label is the witness cycle with one vertex omitted. -/
def Fits (C P : Finset W) : Prop := ∃ a ∈ C, P = C.erase a

lemma Fits.sub (h : Fits C P) : P ⊆ C := by
  obtain ⟨_,_,rfl⟩ := h
  exact erase_subset _ _

lemma Fits.size (h : Fits C P) : P.card + 1 = C.card := by
  obtain ⟨_,ha,rfl⟩ := h
  exact card_erase_add_one ha

lemma Fits.tree (h : Fits C P) (hc : OddCircuit D C) : EvenTreeSize D P := by
  obtain ⟨_,ha,rfl⟩ := h
  exact hc.path ha

lemma Fits.intersect (h : Fits C P) (h' : Fits C Q) (hc : OddCircuit D C) :
    (P ∩ Q).Nonempty := by
  have hs := card_le_card (union_subset h.sub h'.sub)
  have h₁ := h.size
  have h₂ := h'.size
  have h₃ := hc.size
  have h₄ := card_union_add_card_inter P Q
  exact card_pos.mp (by omega)

lemma Fits.change (h : Fits C P) (h' : Fits C Q) (D : SimpleGraph W) (x : W) :
    (contacts D Q x).card ≤ (contacts D P x).card + 1 := by
  obtain ⟨a,_,rfl⟩ := h
  exact (card_le_card (contacts_mono D h'.sub x)).trans (contacts_delete_count D C x a)

lemma Piece.residual (h : Piece D A P) :
    pieces D A = insert P (pieces D (A \ P)) := by
  have eq := h.apart.pieces_union
  rw [union_sdiff_of_subset h.sub,h.toLinked.only,singleton_union] at eq
  exact eq

lemma Tight.rotate_pieces (hp : Tight D x (B i) P) (hx : x ∉ B i) (hy : y ∈ insert x P)
    (hnew : Tight D y (rotated B i x y i) ((insert x P).erase y)) :
    pieces D (rotated B i x y i) =
      insert ((insert x P).erase y) (pieces D (B i \ P)) := by
  have hap := hp.isolated hx
  have he : insert x (B i) = insert x P ∪ (B i \ P) := by
    rw [insert_union,union_sdiff_of_subset hp.part.sub]
  have hlink := hnew.part.toLinked
  unfold rotated
  rw [Function.update_self,he,hap.split_erase hy,(hap.erase_left y).pieces_union,
    hlink.only,singleton_union]

lemma Tight.keep (hp : Tight D x (B i) P) (hx : x ∉ B i) (hy : y ∈ insert x P)
    (hnew : Tight D y (rotated B i x y i) ((insert x P).erase y))
    (hq : Piece D (B j) Q) (hne : Q ≠ P) : Piece D (rotated B i x y j) Q := by
  by_cases e : j = i
  · subst j
    have hm := mem_pieces.mpr hq
    rw [hp.part.residual] at hm
    rw [← mem_pieces,hp.rotate_pieces hx hy hnew]
    exact mem_insert_of_mem ((mem_insert.mp hm).resolve_left hne)
  · unfold rotated
    rwa [Function.update_of_ne e]

lemma Tight.new_or_old (hp : Tight D x (B i) P) (hx : x ∉ B i) (hy : y ∈ insert x P)
    (hnew : Tight D y (rotated B i x y i) ((insert x P).erase y))
    (hq : Piece D (rotated B i x y j) Q) :
    (j = i ∧ Q = (insert x P).erase y) ∨ (Piece D (B j) Q ∧ (j = i → Q ≠ P)) := by
  by_cases e : j = i
  · subst j
    rw [← mem_pieces,hp.rotate_pieces hx hy hnew] at hq
    rcases mem_insert.mp hq with he | hm
    · exact .inl ⟨rfl,he⟩
    have hQ : Piece D (B i) Q := by
      rw [← mem_pieces,hp.part.residual]
      exact mem_insert_of_mem hm
    obtain ⟨a,ha⟩ := hQ.ne
    have hn := (mem_sdiff.mp ((mem_pieces.mp hm).sub ha)).2
    exact .inr ⟨hQ,fun _ eq => hn (eq ▸ ha)⟩
  · unfold rotated at hq
    rw [Function.update_of_ne e] at hq
    exact .inr ⟨hq,fun eq => (e eq).elim⟩

/-- All tests are indexed by their distinct holes. Labels store the owner
and the cycle at the first witness. -/
structure Census (D : SimpleGraph W) (U H : Finset W) (L : Finset (Label W t))
    (T : W → Groups W t) : Prop where
  valid : ∀ x ∈ H, State D U x (T x)
  count : H.card = 1 + ∑ l ∈ L, (l.2.card - 1)
  cycle : ∀ l ∈ L, OddCircuit D l.2
  support : ∀ l ∈ L, l.2 ⊆ H
  separate : ∀ l ∈ L, ∀ m ∈ L, l ≠ m → (l.2 ∩ m.2).card ≤ 1
  witness : ∀ l ∈ L, ∃ x ∈ H, x ∈ l.2 ∧ Tight D x (T x l.1) (l.2.erase x)
  position : ∀ y ∈ H, ∀ l ∈ L, ∃ P, Piece D (T y l.1) P ∧ Fits l.2 P
  classify : ∀ y ∈ H, ∀ i P, Piece D (T y i) P →
    (Disjoint P H ∧ ∀ z ∈ H, Piece D (T z i) P) ∨
    ∃ C, (i,C) ∈ L ∧ Fits C P

def CompleteTests (D : SimpleGraph W) (H : Finset W) (L : Finset (Label W t))
    (T : W → Groups W t) : Prop :=
  ∀ x ∈ H, ∀ i P, Tight D x (T x i) P → ∃ C, (i,C) ∈ L ∧ Fits C P

lemma single_test (h : State D U x B) :
    Census D U {x} ∅ (fun _ => B) := by
  refine ⟨?_,by simp,by simp,by simp,by simp,by simp,by simp,?_⟩
  · intro z hz
    rw [mem_singleton.mp hz]
    exact h
  · intro z _ i P hp
    exact .inl ⟨disjoint_singleton_right.mpr (fun hx => h.free i (hp.sub hx)),fun _ _ => hp⟩

lemma Census.distinct (h : Census D U H L T) {l m : Label W t}
    (hl : l ∈ L) (hm : m ∈ L) (he : l ≠ m) (hf : Fits l.2 P) (hg : Fits m.2 Q) :
    P ≠ Q := by
  rintro rfl
  have hle := (card_le_card (subset_inter hf.sub hg.sub)).trans (h.separate l hl m hm he)
  have := hf.size
  have := (h.cycle _ hl).size
  omega

lemma Census.recorded (h : Census D U H L T) (hy : y ∈ H) (hx : x ∈ H)
    (hp : Piece D (T y i) P) (hm : x ∈ P) : ∃ C, (i,C) ∈ L ∧ Fits C P :=
  (h.classify _ hy i P hp).resolve_left (fun k => disjoint_left.mp k.1 hm hx)

lemma Census.no_overlap (h : Census D U H L T) (hy : y ∈ H)
    (hq : Piece D (T y j) Q)
    (hstat : ∀ z ∈ H, Piece D (T z i) P) (hne : i = j → P ≠ Q) :
    Disjoint P Q := by
  refine disjoint_left.mpr ?_
  intro z hz hz'
  have he := (h.valid y hy).unique ((hstat y hy).sub hz) (hq.sub hz')
  subst j
  exact hne rfl ((hstat y hy).same hq hz hz')

end ErdosNesetrilDelta4
