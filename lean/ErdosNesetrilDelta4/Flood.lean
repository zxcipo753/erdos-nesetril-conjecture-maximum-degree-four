module

public import ErdosNesetrilDelta4.Bounds
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace ErdosNesetrilDelta4.Search

open Finset SimpleGraph

variable {W : Type*} [DecidableEq W]

/-- One simultaneous frontier expansion. -/
def spread (D : SimpleGraph W) [DecidableRel D.Adj] (S F : Finset W) :=
  F ∪ S.filter fun y => ∃ x ∈ F, D.Adj x y

def flood (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) (x : W) :=
  (spread D S)^[S.card] {x}

variable {D : SimpleGraph W} [DecidableRel D.Adj] {S C : Finset W} {x y : W}

lemma spread_iff {F : Finset W} :
    y ∈ spread D S F ↔ y ∈ F ∨ (y ∈ S ∧ ∃ x ∈ F, D.Adj x y) := by
  rw [spread,mem_union,mem_filter]

lemma grow (D : SimpleGraph W) [DecidableRel D.Adj] (S F : Finset W) :
    F ⊆ spread D S F := subset_union_left

lemma flood_exact (D : SimpleGraph W) [DecidableRel D.Adj] (hx : x ∈ S) :
    flood D S x = pieceAt D S x := by
  let F := fun n : ℕ => (spread D S)^[n] {x}
  let P := pieceAt D S x
  have hp : Piece D S P := pieceAt_piece D hx
  have hx' : x ∈ P := mem_pieceAt hx
  have step (n : ℕ) : F (n+1) = spread D S (F n) := Function.iterate_succ_apply' _ _ _
  have bound (n : ℕ) : x ∈ F n ∧ F n ⊆ P ∧ (F n = P ∨ n < (F n).card) := by
    induction n with
    | zero =>
      change x ∈ ({x} : Finset W) ∧ ({x} : Finset W) ⊆ P ∧ _
      exact ⟨mem_singleton_self _,singleton_subset_iff.mpr hx',.inr (by simp [F])⟩
    | succ n ih =>
      rw [step]
      have hs : spread D S (F n) ⊆ P := by
        intro y hy
        rcases spread_iff.mp hy with h|⟨hy,z,hz,hzy⟩
        · exact ih.2.1 h
        exact hp.closed (hp.sub (ih.2.1 hz)) (ih.2.1 hz) hy hzy
      have hg := grow D S (F n)
      refine ⟨hg ih.1,hs,?_⟩
      by_cases he : spread D S (F n) = P
      · exact .inl he
      have small : F n ≠ P := fun eq => he (Subset.antisymm hs (eq.ge.trans hg))
      have strict : F n ⊂ spread D S (F n) := by
        refine ⟨hg,?_⟩
        intro hrev
        apply small
        refine Subset.antisymm ih.2.1 ?_
        have closed : ClosedIn D P (· ∈ F n) := by
          intro z _ hz v hv ha
          exact hrev (spread_iff.mpr (.inr ⟨hp.sub hv,z,hz,ha⟩))
        exact fun _ hy => hp.propagate closed hx' ih.1 hy
      exact .inr (Nat.succ_le_of_lt (ih.2.2.resolve_left small) |>.trans_lt (card_lt_card strict))
  obtain ⟨_,hs,he⟩ := bound S.card
  exact he.resolve_right (not_lt_of_ge (card_le_card (hs.trans hp.sub)))

def components (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) :=
  S.image (flood D S)

lemma components_exact (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) :
    components D S = pieces D S := by
  ext P
  rw [components,mem_image,mem_pieces]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [flood_exact D hx]
    exact pieceAt_piece D hx
  · intro hp
    obtain ⟨x,hx⟩ := hp.ne
    have h := hp.sub hx
    exact ⟨x,h,(flood_exact D h).trans ((pieceAt_piece D h).same hp (mem_pieceAt h) hx)⟩

def neighbors (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) (x : W) :=
  S.filter (D.Adj x)

omit [DecidableEq W] in
lemma neighbors_exact (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) (x : W) :
    neighbors D S x = contacts D S x := by
  ext y
  rw [neighbors,mem_filter,mem_contacts]

def edgeCount (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) : ℕ :=
  (∑ x ∈ S, (neighbors D S x).card) / 2

omit [DecidableEq W] in
lemma edgeCount_exact (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) :
    edgeCount D S = edgesIn D S := by
  simp only [edgeCount,neighbors_exact,edgesIn,volume]

def treeCount (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) : ℕ :=
  ((components D S).filter fun P => P.card % 2 = 0 ∧ edgeCount D P + 1 = P.card).card

lemma treeCount_exact (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) :
    treeCount D S = bonus D S := by
  unfold treeCount bonus
  rw [components_exact]
  congr 1
  ext P
  simp only [mem_filter,EvenTreeSize,edgeCount_exact,Nat.even_iff]

def costs {t : ℕ} (D : SimpleGraph W) [DecidableRel D.Adj] (B : Groups W t) : ℕ × ℕ :=
  (∑ i, (edgeCount D (B i) + treeCount D (B i)), ∑ i, edgeCount D (B i))

lemma costs_exact {t : ℕ} (D : SimpleGraph W) [DecidableRel D.Adj] (B : Groups W t) :
    costs D B = potential D B := by
  simp only [costs,potential,total,firstCost,edgeCount_exact,treeCount_exact]

end ErdosNesetrilDelta4.Search
