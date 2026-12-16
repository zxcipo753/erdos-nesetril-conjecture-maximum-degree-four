module

public import ErdosNesetrilDelta4.Flood

@[expose] public section

namespace ErdosNesetrilDelta4.Search

open Finset SimpleGraph

variable {W : Type*}

def doubleCover (D : SimpleGraph W) : SimpleGraph (W × Fin 2) where
  Adj x y := D.Adj x.1 y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (D : SimpleGraph W) [DecidableRel D.Adj] : DecidableRel (doubleCover D).Adj :=
  fun x y => inferInstanceAs (Decidable (D.Adj x.1 y.1 ∧ x.2 ≠ y.2))

variable [LinearOrder W]

def pivot (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) (x : W) :=
  let P := flood D S x
  if h : P.Nonempty then P.min' h else x

def parity (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) (x : W) : Fin 2 :=
  let R := flood (doubleCover D) (S ×ˢ univ) (pivot D S x,0)
  if (x,0) ∈ R then 0 else 1

variable {D : SimpleGraph W} [DecidableRel D.Adj] {S : Finset W} {x y : W}

lemma pivot_inside (D : SimpleGraph W) [DecidableRel D.Adj] (hx : x ∈ S) :
    pivot D S x ∈ pieceAt D S x := by
  have hp : (flood D S x).Nonempty := ⟨x,by rw [flood_exact D hx]; exact mem_pieceAt hx⟩
  unfold pivot
  dsimp only
  rw [dite_eq_left hp,← flood_exact D hx]
  exact min'_mem _ _

lemma pivot_same (hx : x ∈ S) (hy : y ∈ S) (h : D.Adj x y) :
    pivot D S x = pivot D S y := by
  have hp := pieceAt_piece D hx
  have eq := hp.same (pieceAt_piece D hy) (hp.closed hx (mem_pieceAt hx) hy h) (mem_pieceAt hy)
  have heq : flood D S x = flood D S y :=
    (flood_exact D hx).trans (eq.trans (flood_exact D hy).symm)
  have h₁ : (flood D S x).Nonempty := ⟨x,by rw [flood_exact D hx]; exact mem_pieceAt hx⟩
  have h₂ : (flood D S y).Nonempty := ⟨y,by rw [flood_exact D hy]; exact mem_pieceAt hy⟩
  unfold pivot
  dsimp only
  rw [dite_eq_left h₁,dite_eq_left h₂]
  exact le_antisymm (min'_le _ _ (heq.symm ▸ min'_mem _ h₂))
    (min'_le _ _ (heq ▸ min'_mem _ h₁))

lemma parity_exact {c : W → Fin 2} (h : ProperOn D S c) (hx : x ∈ S) :
    parity D S x = if c x = c (pivot D S x) then 0 else 1 := by
  let r := pivot D S x
  let A := S ×ˢ (univ : Finset (Fin 2))
  let F := pieceAt (doubleCover D) A (r,0)
  have hp := pieceAt_piece D hx
  have hr : r ∈ pieceAt D S x := pivot_inside D hx
  have hr' : (r,(0 : Fin 2)) ∈ A := mem_product.mpr ⟨hp.sub hr,mem_univ _⟩
  have hf : Piece (doubleCover D) A F := pieceAt_piece _ hr'
  have base : (r,0) ∈ F := mem_pieceAt hr'
  have reachable : ∀ z ∈ pieceAt D S x, ∃ a, (z,a) ∈ F := by
    have hcl : ClosedIn D (pieceAt D S x) (fun z => ∃ a, (z,a) ∈ F) := by
      rintro z _ ⟨a,ha⟩ w hw hzw
      obtain ⟨b,hb,hne⟩ := exists_mem_ne
        (show 1 < (Finset.univ : Finset (Fin 2)).card by simp) a
      exact ⟨b,hf.closed (hf.sub ha) ha (mem_product.mpr ⟨hp.sub hw,hb⟩)
        ⟨hzw,hne.symm⟩⟩
    exact fun z hz => hp.propagate hcl hr ⟨0,base⟩ hz
  let good := fun z : W × Fin 2 => z.2 = 0 ↔ c z.1 = c r
  have closed : ClosedIn (doubleCover D) F good := by
    rintro ⟨u,a⟩ hu ha ⟨v,b⟩ hv hab
    have hc : c u ≠ c v := h (mem_product.mp (hf.sub hu)).1 (mem_product.mp (hf.sub hv)).1 hab.1
    change a = 0 ↔ c u = c r at ha
    have hn : a ≠ b := hab.2
    change b = 0 ↔ c v = c r
    omega
  have test : (x,(0 : Fin 2)) ∈ F ↔ c x = c r := by
    constructor
    · intro he
      exact (hf.propagate closed base (show good (r,0) by simp [good]) he).mp rfl
    · intro he
      obtain ⟨a,ha⟩ := reachable x (mem_pieceAt hx)
      have heq : a = 0 := (hf.propagate closed base (show good (r,0) by simp [good]) ha).mpr he
      exact heq ▸ ha
  change (if (x,(0 : Fin 2)) ∈ flood (doubleCover D) A (r,0) then 0 else 1) = _
  rw [flood_exact _ hr']
  change (if (x,(0 : Fin 2)) ∈ F then 0 else 1) = if c x = c r then 0 else 1
  simp only [test]

lemma parity_proper (h : BipartiteOn D S) : ProperOn D S (parity D S) := by
  obtain ⟨c,hc⟩ := h
  intro x hx y hy ha
  rw [parity_exact hc hx,parity_exact hc hy,pivot_same hx hy ha]
  have := hc hx hy ha
  split <;> split <;> omega

def bipTest (D : SimpleGraph W) [DecidableRel D.Adj] (S : Finset W) : Bool :=
  decide (∀ x ∈ S, ∀ y ∈ S, D.Adj x y → parity D S x ≠ parity D S y)

lemma bipTest_iff : bipTest D S = true ↔ BipartiteOn D S := by
  rw [bipTest,decide_eq_true_eq]
  exact ⟨fun h => ⟨parity D S,fun x hx y hy => h x hx y hy⟩,
    fun h _ hx _ hy => parity_proper h hx hy⟩

end ErdosNesetrilDelta4.Search
