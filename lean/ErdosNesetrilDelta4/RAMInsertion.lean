module

public import ErdosNesetrilDelta4.RAMColors

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset SimpleGraph
open scoped Classical

noncomputable def pickColor (s : Finset (Fin 20)) : Fin 20 :=
  if h : s.Nonempty then s.min' h else 0

lemma pick_single (c : Fin 20) : pickColor {c} = c := by
  simp [pickColor]

namespace Stage

variable {α : Type*}

def canvas (a : Stage α) : Planes α 32 :=
  fun i _ y => if i.val = 20 then y ∈ a.1 else a.2 y = ⟨i.val%20,by omega⟩

noncomputable def restore [Fintype α] (d : α) (p : Planes α 32) : Stage α :=
  (univ.filter (p 20 d),fun y =>
    pickColor (univ.filter fun i => p ⟨i.val,i.isLt.trans (by decide)⟩ d y))

lemma restore_canvas [Fintype α] (d : α) (a : Stage α) : restore d (canvas a) = a := by
  apply Prod.ext
  · ext y
    simp [restore,canvas]
  funext y
  have eq : (univ.filter fun i : Fin 20 =>
      canvas a ⟨i.val,i.isLt.trans (by decide)⟩ d y) = {a.2 y} := by
    ext i
    simp [canvas,i.isLt.ne,Nat.mod_eq_of_lt i.isLt,eq_comm]
  exact (congrArg pickColor eq).trans (pick_single _)

end Stage

variable {W : Input → Type*} {D : Domain W}

lemma Colored.canvas {a : ∀ w, Stage (W w)} (h : D.Colored a) :
    D.Signals (fun w => Stage.canvas (a w)) := by
  intro i _ _ y hy
  by_cases e : i.val = 20
  · exact (h.1 _ hy).congr fun _ => by simp [Stage.canvas,e]
  exact (h.2 _ hy ⟨i.val%20,by omega⟩).congr fun _ => by simp [Stage.canvas,e]

variable [∀ w, Fintype (W w)]

lemma colored_restore {p : ∀ w, Planes (W w) 32} (h : D.Signals p) :
    D.Colored (fun w => Stage.restore (D.get w 0) (p w)) := by
  constructor
  · exact fun _ hy => (h 20 _ D.origin _ hy).congr fun _ => by simp only [Stage.restore,mem_filter_univ]
  intro y hy
  let s := fun w => univ.filter fun i : Fin 20 =>
    p w ⟨i.val,i.isLt.trans (by decide)⟩ (D.get w 0) (y w)
  have hs : Fixed s := Fixed.finiteSet fun i =>
    (h ⟨i.val,i.isLt.trans (by decide)⟩ _ D.origin _ hy).congr fun _ => by simp only [s,mem_filter_univ]
  exact hs.map pickColor

variable [∀ w, LinearOrder (W w)] {H : ∀ w, SimpleGraph (W w)}
  [∀ w, DecidableRel (H w).Adj]

def advance (D : Domain W) (w : Input) (G : SimpleGraph (W w)) [DecidableRel G.Adj]
    (a : Stage (W w)) : Stage (W w) :=
  let j := a.1.card
  Search.extend G 24 (by decide : 1 ≤ 10) (D.get w (if j < D.width w then j else 0)) a

def stages (D : Domain W) (w : Input) (G : SimpleGraph (W w)) [DecidableRel G.Adj]
    (j : ℕ) : Stage (W w) :=
  (D.advance w G)^[j] (∅,fun _ => 0)

def solution (D : Domain W) (w : Input) (G : SimpleGraph (W w)) [DecidableRel G.Adj] :=
  (D.stages w G (D.width w)).2

/-- The changing prefix and its colors are saved together. Its cardinality
is the next enumeration index, including after a restart of the inner loop. -/
lemma Ready.solution (r : D.Ready H) :
    D.Paints (fun w => D.solution w (H w)) := by
  have hi : D.Colored (fun _ => (∅,fun _ => 0)) :=
    ⟨SetOf.empty D,fun _ _ => Fixed.const _⟩
  have ok := iterateRecords (X := fun w => Stage (W w))
    (step := fun w => D.advance w (H w)) r.space (fun _ => Stage.canvas)
    (fun w => Stage.restore (D.get w 0)) (fun _ => Stage.restore_canvas _) D.Colored
    (fun _ g => g.canvas) (fun _ g => colored_restore g) D.size hi
    (fun _ g => r.extend (D.safe_ok (D.card g.1)) g)
  exact ok.2

theorem solution_ok (D : Domain W) (w : Input) (G : SimpleGraph (W w))
    [DecidableRel G.Adj] (hd : ∀ z, G.degree z ≤ 24)
    (hc : ∀ Q : Finset (W w), G.IsClique (Q : Set (W w)) →
      (∑ z ∈ Q, reciprocal 10 (G.degree z)) ≤ 8/5) :
    ProperOn G univ (D.solution w G) := by
  have inv (j : ℕ) (hj : j ≤ D.width w) :
      let a := D.stages w G j
      a.1.card = j ∧ (∀ x, x ∈ a.1 ↔ D.key w x < j) ∧ ProperOn G a.1 a.2 := by
    induction j with
    | zero => simp [stages,ProperOn]
    | succ j ih =>
      let a := D.stages w G j
      obtain ⟨e,h,hp⟩ := ih (Nat.le_of_succ_le hj)
      let x := D.get w j
      have ex : D.key w x = j := D.index w j hj
      have hn : x ∉ a.1 := fun hm => (Nat.lt_irrefl j) (ex ▸ (h x).mp hm)
      have ht (z : W w) : G.degree z < 3*10 := (hd z).trans_lt (by decide)
      have done := Search.result_done hd ht hc (Search.paired_ok (t := 10) hp hn)
      have en : D.stages w G (j+1) = Search.extend G 24 (by decide : 1 ≤ 10) x a := by
        rw [stages,Function.iterate_succ_apply']
        change D.advance w G a = _
        simp only [advance,show a.1.card = j from e,ite_eq_left (show j < D.width w from hj),x]
      rw [en]
      simp only [Search.extend,ite_eq_right hn,Search.cache_eq]
      refine ⟨(card_insert_of_notMem hn).trans (congrArg Nat.succ e),?_,Search.paint_ok _ done⟩
      intro y
      rw [mem_insert,h,← (D.injective w).eq_iff,ex]
      omega
  obtain ⟨_,cov,ok⟩ := inv _ le_rfl
  have full : (D.stages w G (D.width w)).1 = univ := by
    ext y
    exact (cov y).trans (iff_of_true (D.lt _ _) (mem_univ _))
  unfold solution
  exact full ▸ ok

end ErdosNesetrilDelta4.RAM.Domain
