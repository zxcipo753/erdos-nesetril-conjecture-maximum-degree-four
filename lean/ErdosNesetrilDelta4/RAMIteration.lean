module

public import ErdosNesetrilDelta4.RAMRecursor

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset
open scoped Classical

lemma Agrees.bind {v w : Input} {x : Key} {S : Finset Key} (h : Agrees (S.erase x) v w)
    (y : Vector) : Agrees S (v.bind x y) (w.bind x y) := by
  refine ⟨h.1,fun z hz => ?_⟩
  by_cases he : z = x
  · subst z
    funext k
    simp only [Input.get,Input.bind,Function.update_self,h.1]
  have hs := h.2 z (mem_erase.mpr ⟨he,hz⟩)
  funext k
  simpa only [Input.get,Input.bind,Function.update_of_ne he] using congrFun hs k

def inputRow (x : Key) (w : Input) (j : ℕ) :=
  if j < w.N then w.get x j else 0

lemma row_reads {x : Key} (hx : x.2 = true) : Reads (inputRow x) := by
  intro i hi hi'
  exact (Easy.vector x hx hi hi').congr fun w => (ite_eq_left (hi' w)).symm

lemma row_bound {x : Key} (w : Input) (y : Vector)
    (small : ∀ i < w.N, y i ≤ w.N) (outside : ∀ i, w.N ≤ i → y i = 0) :
    inputRow x (w.bind x y) = y := by
  funext i
  by_cases h : i < w.N
  · simp only [inputRow,Input.get,Input.bind,ite_eq_left h,Function.update_self,min_eq_right (small i h)]
  simp only [inputRow,Input.bind,outside i (le_of_not_gt h)]
  exact ite_eq_right h

/-- The loop clock can be any polynomial scalar. Only the stored values
and array extents, not the number of iterations, are restricted by N. -/
theorem Reads.iteration {a : Input → ℕ} {V : Input → ℕ → Vector} {G : Input → Vector → Vector}
    (ha : Easy a) (init : Reads (fun w => V w 0))
    (stepV : ∀ y, Reads y → Reads (fun w => G w (y w)))
    (succV : ∀ w j, V w (j+1) = G w (V w j))
    (small : ∀ w j, j ≤ a w → ∀ i < w.N, V w j i ≤ w.N)
    (outside : ∀ w j i, w.N ≤ i → V w j i = 0) :
    Reads (fun w => V w (a w)) := by
  have rows (j : ℕ) : Reads (fun w => V w j) := by
    induction j with
    | zero => exact init
    | succ j ih =>
      have eq : (fun w => V w (j+1)) = fun w => G w (V w j) := funext fun w => succV w j
      rw [eq]
      exact stepV _ ih
  choose R _compiled localV using fun j => (rows j).compile
  intro i hi hi'
  obtain ⟨I,hI⟩ := hi.support
  obtain ⟨x,hx,freshX⟩ := fresh (fun j => R j ∪ I) true
  have independent (w : Input) (y : Vector) (j : ℕ) :
      V (w.bind x y) j = V w j := by
    funext l
    by_cases hl : l < w.N
    · exact localV j _ _ ((w.bind_agrees (freshX j) y).sub subset_union_left) l hl
    rw [outside _ _ _ (show (w.bind x y).N ≤ l from le_of_not_gt hl),
      outside _ _ _ (le_of_not_gt hl)]
  let nextV := fun w => G w (inputRow x w)
  have nextEq (w : Input) (j : ℕ) (hj : j < a w) :
      nextV (w.bind x (V w j)) = V w (j+1) := by
    rw [← independent w (V w j) (j+1),succV]
    unfold nextV
    rw [row_bound w _ (small w j hj.le) (outside w j),independent]
  have lastEq (w : Input) :
      (w.bind x (V w (a w))).get x (i (w.bind x (V w (a w)))) = V w (a w) (i w) := by
    rw [hI _ w ((w.bind_agrees (freshX 0) _).sub subset_union_right)]
    simp only [Input.get,Input.bind,Function.update_self,min_eq_right (small w _ le_rfl _ (hi' w))]
  obtain ⟨U,hu,lu⟩ := (stepV _ (row_reads hx)).compile
  obtain ⟨_,W,lw,hw⟩ := Easy.vector x hx hi hi'
  obtain ⟨⟨A,hA⟩,S,ls,hs⟩ := ha
  obtain ⟨T,ht,lt⟩ := init.compile
  refine ⟨⟨Cost.size,fun w => small w _ le_rfl _ (hi' w)⟩,S ∪ T ∪ (U.erase x ∪ W.erase x),?_,
    recursor hx hs hA ht hu hw small (fun w j hj _ _ => congrFun (nextEq w j hj) _) lastEq⟩
  intro v w he
  have es : Agrees S v w := (he.sub subset_union_left).sub subset_union_left
  have et : Agrees T v w := (he.sub subset_union_left).sub subset_union_right
  have eu : Agrees (U.erase x) v w := (he.sub subset_union_right).sub subset_union_left
  have ew : Agrees (W.erase x) v w := (he.sub subset_union_right).sub subset_union_right
  have eq := ls _ _ es
  have same (j : ℕ) (hj : j ≤ a w) : V v j = V w j := by
    induction j with
    | zero =>
      funext l
      by_cases hl : l < w.N
      · exact lt v w et l hl
      have := he.1
      rw [outside v _ _ (by omega),outside w _ _ (by omega)]
    | succ j ih =>
      have g := ih (by omega)
      funext l
      by_cases hl : l < w.N
      · rw [← nextEq v j (by omega),← nextEq w j hj,g]
        exact lu _ _ (eu.bind _) l hl
      have := he.1
      rw [outside v _ _ (by omega),outside w _ _ (by omega)]
  dsimp only
  rw [← lastEq v,← lastEq w,eq,same _ le_rfl]
  exact lw _ _ (ew.bind _)

end ErdosNesetrilDelta4.RAM
