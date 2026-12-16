module

public import Mathlib.Algebra.Group.Fin.Basic
public import ErdosNesetrilDelta4.Partial
public import ErdosNesetrilDelta4.Potential

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} {D : SimpleGraph W} {S A B : Finset W} {x y : W}

def BipartiteOn (D : SimpleGraph W) (S : Finset W) : Prop :=
  ∃ c : W → Fin 2, ProperOn D S c

lemma BipartiteOn.mono (h : BipartiteOn D S) (hsub : A ⊆ S) : BipartiteOn D A :=
  ⟨h.choose,h.choose_spec.mono hsub⟩

variable [DecidableEq W]

lemma BipartiteOn.leaf (h : BipartiteOn D S) (hx : x ∉ S)
    (hd : (contacts D S x).card ≤ 1) : BipartiteOn D (insert x S) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd',_⟩ := hc.greedy hx (by omega)
  exact ⟨d,hd'⟩

lemma Apart.bipartite_union (h : Apart D A B) (ha : BipartiteOn D A) (hb : BipartiteOn D B) :
    BipartiteOn D (A ∪ B) := by
  obtain ⟨a,h₁⟩ := ha
  obtain ⟨b,h₂⟩ := hb
  refine ⟨fun z => if z ∈ A then a z else b z,?_⟩
  intro i hi j hj hij
  dsimp only
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · rw [ite_eq_left hi,ite_eq_left hj]
    exact h₁ hi hj hij
  · exact ((h hi hj).2 hij).elim
  · exact ((h hj hi).2 hij.symm).elim
  · rw [ite_eq_right (fun h' => (h h' hi).1 rfl),ite_eq_right (fun h' => (h h' hj).1 rfl)]
    exact h₂ hi hj hij

/-- Flip each component independently. A single contact in each component
can always be put on side zero before inserting the new vertex on side one. -/
theorem BipartiteOn.insert_sparse (h : BipartiteOn D S) (hx : x ∉ S)
    (hs : ∀ C ∈ pieces D S, (contacts D C x).card ≤ 1) :
    BipartiteOn D (insert x S) := by
  obtain ⟨c,hc⟩ := h
  let side := fun C => ∃ z ∈ contacts D C x, c z = 1
  let f (i : W) : Fin 2 := if i = x then 1 else
    if side (pieceAt D S i) then 1 - c i else c i
  have hzero (i : W) (hi : i ∈ S) (ha : D.Adj x i) : f i = 0 := by
    have hn : i ≠ x := ha.ne.symm
    have he : side (pieceAt D S i) ↔ c i = 1 := by
      have hm : i ∈ contacts D (pieceAt D S i) x := mem_contacts.mpr ⟨mem_pieceAt hi,ha⟩
      constructor
      · rintro ⟨z,hz,hz'⟩
        rw [card_le_one.mp (hs _ (mem_pieces.mpr (pieceAt_piece D hi))) i hm z hz]
        exact hz'
      · exact fun k => ⟨i,hm,k⟩
    unfold f
    rw [ite_eq_right hn]
    by_cases he' : c i = 1
    · rw [ite_eq_left (he.mpr he'), he', sub_self]
    · rw [ite_eq_right (mt he.mp he')]
      omega
  have hold : ProperOn D S f := by
    intro i hi j hj hij
    have hp := pieceAt_piece D hi
    have he := hp.same (pieceAt_piece D hj) (hp.closed hi (mem_pieceAt hi) hj hij) (mem_pieceAt hj)
    have hni : i ≠ x := fun eq => hx (eq ▸ hi)
    have hnj : j ≠ x := fun eq => hx (eq ▸ hj)
    unfold f
    rw [ite_eq_right hni, ite_eq_right hnj, he]
    have hne := hc hi hj hij
    split
    · intro eq
      exact hne (sub_right_inj.mp eq)
    · exact hne
  refine ⟨f,?_⟩
  have hfx : f x = 1 := ite_eq_left rfl
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
  · exact (hij.ne rfl).elim
  · rw [hfx,hzero _ hj' hij]
    decide
  · rw [hfx,hzero _ hi' hij.symm]
    decide
  · exact hold hi' hj' hij

lemma blocked_two (h : BipartiteOn D S) (hx : x ∉ S)
    (hn : ¬ BipartiteOn D (insert x S)) : 2 ≤ (contacts D S x).card := by
  by_contra! h'
  exact hn (h.leaf hx (by omega))

lemma Linked.insert_adj (ha : Linked D A) (hy : y ∈ A) (hxy : D.Adj x y) :
    Linked D (insert x A) := by
  refine ⟨⟨x,mem_insert_self _ _⟩,?_⟩
  intro P hp a ha' hpa b hb
  have hp' : ClosedIn D A P :=
    fun _ hi k _ hj hij => hp (mem_insert_of_mem hi) k (mem_insert_of_mem hj) hij
  have hpy : P y := by
    rcases mem_insert.mp ha' with he | hm
    · exact hp (mem_insert_self _ _) (he ▸ hpa) (mem_insert_of_mem hy) hxy
    · exact ha.propagate hp' hm hpa hy
  rcases mem_insert.mp hb with he | hm
  · rw [he]
    exact hp (mem_insert_of_mem hy) hpy (mem_insert_self _ _) hxy.symm
  · exact ha.propagate hp' hy hpy hm

lemma blocked_path (h : BipartiteOn D S) (hx : x ∉ S)
    (hn : ¬ BipartiteOn D (insert x S)) (hd : (contacts D S x).card = 2) :
    ∃ A ∈ pieces D S, contacts D A x = contacts D S x ∧ Piece D (insert x S) (insert x A) := by
  have he : ∃ A ∈ pieces D S, 2 ≤ (contacts D A x).card := by
    by_contra! hsmall
    exact hn (h.insert_sparse hx (fun A hA => Nat.le_of_lt_succ (hsmall A hA)))
  obtain ⟨A,hA,h2⟩ := he
  have ha := mem_pieces.mp hA
  have heq := eq_of_subset_of_card_le (contacts_mono D ha.sub x) (hd.le.trans h2)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (contacts D A x).card by omega)
  obtain ⟨hy,hxy⟩ := mem_contacts.mp hy
  refine ⟨A,hA,heq,ha.toLinked.insert_adj hy hxy,insert_subset_insert x ha.sub,?_⟩
  intro i _ hi j hj hij
  rcases mem_insert.mp hj with he | hj
  · exact mem_insert.mpr (.inl he)
  apply mem_insert_of_mem
  rcases mem_insert.mp hi with he | hi
  · rw [he] at hij
    have hm : j ∈ contacts D A x := heq.symm ▸ mem_contacts.mpr ⟨hj,hij⟩
    exact (mem_contacts.mp hm).1
  · exact ha.closed (ha.sub hi) hi hj hij

lemma blocked_linked (hc : Linked D S) (hx : x ∈ S) (hn : ¬ BipartiteOn D S)
    (hb : BipartiteOn D (S.erase x)) (hd : (contacts D S x).card = 2) :
    Linked D (S.erase x) := by
  have ht : (contacts D (S.erase x) x).card = 2 := by
    rw [contacts_erase,erase_eq_of_notMem,hd]
    exact fun h => D.irrefl (mem_contacts.mp h).2
  obtain ⟨A,hA,_,hp⟩ := blocked_path hb (notMem_erase _ _) (by rwa [insert_erase hx]) ht
  rw [insert_erase hx] at hp
  have h : Piece D S S := ⟨hc,Subset.rfl,fun _ _ _ _ hy _ => hy⟩
  have he := hp.same h (mem_insert_self _ _) hx
  have hsub := (mem_pieces.mp hA).sub
  have hEq : S.erase x = A := by
    apply Subset.antisymm _ hsub
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact (mem_insert.mp (he.symm ▸ hy : y ∈ insert x A)).resolve_left hne
  rw [hEq]
  exact (mem_pieces.mp hA).toLinked

end ErdosNesetrilDelta4
