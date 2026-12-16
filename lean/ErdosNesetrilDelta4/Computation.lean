module

public import ErdosNesetrilDelta4.Bounds
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open SimpleGraph

/-- Finite programs on natural-number registers. An instruction may perform
one indirect access, a unit increment/decrement, a reset, or a zero test. -/
inductive Instruction where
  | zero (i : ℕ)
  | inc (i : ℕ)
  | dec (i : ℕ)
  | load (dst addr : ℕ)
  | store (addr src : ℕ)
  | ifZero (i yes no : ℕ)

abbrev Program := List Instruction

structure Machine where
  pc : ℕ
  mem : ℕ → ℕ

def step (P : Program) (s : Machine) : Machine :=
  let put := fun i v => Machine.mk (s.pc+1) (Function.update s.mem i v)
  match P[s.pc]? with
  | none => s
  | some (.zero i) => put i 0
  | some (.inc i) => put i (s.mem i + 1)
  | some (.dec i) => put i (s.mem i - 1)
  | some (.load dst addr) => put dst (s.mem (s.mem addr))
  | some (.store addr src) => put (s.mem addr) (s.mem src)
  | some (.ifZero i yes no) => ⟨if s.mem i = 0 then yes else no, s.mem⟩

def run (P : Program) (n : ℕ) (s : Machine) : Machine := (step P)^[n] s

lemma run_add (P : Program) (n m : ℕ) (s : Machine) :
    run P (n + m) s = run P n (run P m s) := Function.iterate_add_apply _ _ _ _

lemma halted (P : Program) (s : Machine) (h : P.length ≤ s.pc) (n : ℕ) : run P n s = s := by
  have he : step P s = s := by simp [step,List.getElem?_eq_none h]
  exact Function.iterate_fixed he n

variable {V : Type*} [Fintype V]

/-- Register zero gives n. The input and output matrices start at address 1. -/
def cell (f : V ≃ Fin (Fintype.card V)) (a b : V) :=
  1 + (f a).val * Fintype.card V + (f b).val

def initial (G : SimpleGraph V) [DecidableRel G.Adj] (f : V ≃ Fin (Fintype.card V)) : Machine :=
  ⟨0,fun r =>
    if r = 0 then Fintype.card V else
    let i := (r-1) / Fintype.card V
    let j := (r-1) % Fintype.card V
    if hi : i < Fintype.card V then
      if hj : j < Fintype.card V then
        if G.Adj (f.symm ⟨i,hi⟩) (f.symm ⟨j,hj⟩) then 1 else 0
      else 0
    else 0⟩

end ErdosNesetrilDelta4.RAM
