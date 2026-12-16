module

public import ErdosNesetrilDelta4.RAMMatrix

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Matrix

open Finset SimpleGraph Board
open scoped Classical

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (f : V ≃ Fin (Fintype.card V))

def input := encoded (initial G f).mem

lemma input_order : order (input G f) = Fintype.card V := by
  rw [input,order_encoded]
  simp [initial]

def labels : V ↪ Label (input G f) where
  toFun x := ⟨(f x).val,by rw [input_order]; exact Nat.lt_succ_of_lt (f x).isLt⟩
  inj' := fun _ _ e => f.injective (Fin.ext (congrArg (fun a : Label (input G f) => a.val) e))

lemma live (x : V) : present (input G f) (labels G f x) := by
  change (f x).val < order (input G f)
  rw [input_order]
  exact (f x).isLt

lemma address (x y : V) :
    idx (input G f) (labels G f x) (labels G f y) + 1 = cell f x y := by
  change (f x).val * order (input G f) + (f y).val + 1 = _
  rw [input_order,cell]
  omega

lemma representation [LinearOrder V] : (board (input G f)).Represents (labels G f) G univ := by
  unfold board
  apply reset_rep
  · intro a
    rw [mem_filter_univ]
    constructor
    · intro h
      have ha : a.val < Fintype.card V := (show a.val < order (input G f) from h).trans_eq
        (input_order G f)
      refine ⟨f.symm ⟨a.val,ha⟩,Fin.ext ?_⟩
      change (f (f.symm ⟨a.val,ha⟩)).val = a.val
      rw [f.apply_symm_apply]
    rintro ⟨x,rfl⟩
    exact live _ _ _
  · exact fun _ _ h => ⟨(mem_filter_univ _).mpr h.1,(mem_filter_univ _).mpr h.2.1⟩
  intro x y
  have e (j : ℕ) : (input G f).get matrix j = (initial G f).mem (j+1) := by
    have h := bit_bound (G := G) f (j+1) (by omega)
    have a := pad_floor ((initial G f).mem 0)
    simp only [input,Input.get,encoded,matrix,↓reduceIte]
    exact min_eq_right (by omega)
  rw [link,and_iff_right (live _ _ _),and_iff_right (live _ _ _),e,address,input_bit]
  by_cases h : G.Adj x y <;> simp [h]

lemma solved (hd : ∀ z, G.degree z ≤ 4) :
    ∃ c : (conflictGraph G).Coloring (Fin 20),
    ∀ x y : V, ∀ e : G.Adj x y,
      answer (input G f) (idx (input G f) (labels G f x) (labels G f y)) = (c (site e)).val := by
  let : LinearOrder V := LinearOrder.lift' f f.injective
  let w := input G f
  have size : Fintype.card V ≤ domain.width w :=
    (input_order G f).symm.trans_le (Nat.le_succ _)
  have h := representation G f
  have solved := env.correct w (h.trace hd size)
  have hp := h.pulls solved
  let c := fun e : G.edgeSet => env.solve w (board w) (code (labels G f) e)
  exact ⟨Coloring.mk c (fun ha => hp (mem_univ _) (mem_univ _) ha),
    fun x y _ => output_at _ _ _ (live G f x) (live G f y)⟩

/-- Uniform even for empty graphs. The scratch limit and the exponents
are fixed before the host, vertex enumeration and input bits are supplied. -/
theorem program :
    ∃ P : RAM.Program, ∃ A k : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ 4) → ∀ f : V ≃ Fin (Fintype.card V),
        ∃ s ≤ A * (Fintype.card V + 1)^k,
          let out := RAM.run P s (RAM.initial G f)
          P.length ≤ out.pc ∧ ∃ c : (conflictGraph G).Coloring (Fin 20),
            ∀ a b : V, ∀ h : G.Adj a b, out.mem (RAM.cell f a b) = (c (site h)).val := by
  obtain ⟨P,A,k,h⟩ := answer_ok.machine
  refine ⟨P,A,k,?_⟩
  intro V _ _ G _ hd f
  let m := (initial G f).mem
  have n : m 0 = Fintype.card V := by simp [m, initial]
  obtain ⟨s,hs,halt,written⟩ := h m (fun i hi => bit_bound (G := G) f i hi)
  rw [n] at hs
  obtain ⟨c,hc⟩ := solved G f hd
  refine ⟨s,hs,halt,c,?_⟩
  intro a b e
  let i := idx (input G f) (labels G f a) (labels G f b)
  have eq : 1+i = cell f a b := (Nat.add_comm _ _).trans (address G f a b)
  have lt : i < pad (m 0) := index_lt _ _ _
  have z := written i lt
  rw [eq] at z
  exact z.trans (hc _ _ e)

end ErdosNesetrilDelta4.RAM.Matrix
