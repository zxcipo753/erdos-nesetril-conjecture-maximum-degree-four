module

public import ErdosNesetrilDelta4.RAMCompile

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Matrix

open Finset SimpleGraph Board
open scoped Classical

def scalar : Key := (fun _ => false,false)
def matrix : Key := (fun _ => false,true)

/-- On auxiliary inputs outside the intended encoding use the empty
graph. A single dummy vertex keeps every enumeration nonempty. -/
def order (w : Input) :=
  let n := w.get scalar 0
  if pad n ≤ w.N then n else 0

lemma size (w : Input) : pad (order w) ≤ w.N := by
  unfold order
  dsimp only
  split
  · assumption
  exact w.floor

lemma order_ok : Easy order := by
  have h := Easy.scalar scalar rfl
  exact (h.pad.le Easy.inputSize).choose h (.const 0)

lemma order_encoded (m : Mem) : order (encoded m) = m 0 := by
  have h := (Nat.le_succ _).trans (pad_large (m 0))
  simp [order,encoded,Input.get,scalar,min_eq_right h]

abbrev Label (w : Input) := Fin (order w + 1)

def domain : Domain Label where
  width w := order w + 1
  size := order_ok.add (.const 1)
  pos _ := Nat.succ_pos _
  bound w := (pad_large _).trans (size w)
  key _ x := x.val
  get w j := if h : j < order w + 1 then ⟨j,h⟩ else 0
  lt _ x := x.isLt
  roundtrip _ x := by rw [dite_eq_left x.isLt]
  index _ j h := by rw [dite_eq_left h]

theorem env : domain.Env where
  space w := (pad_space _).trans_le (size w)
  clock w := (pad_clock _).trans (size w)
  order _ _ _ := Iff.rfl

def idx (w : Input) (x y : Label w) := x.val * order w + y.val

lemma index_ok {x y : ∀ w, Label w} (a : domain.Value x) (b : domain.Value y) :
    Easy (fun w => idx w (x w) (y w)) := (Easy.mul a order_ok).add b

lemma index_lt (w : Input) (x y : Label w) : idx w x y < w.N := by
  have a : x.val ≤ order w := Nat.le_of_lt_succ x.isLt
  have b : y.val ≤ order w := Nat.le_of_lt_succ y.isLt
  have h := size w
  have k : (order w + 1)*(order w + 1) ≤ pad (order w) := by
    rw [← pad_space]
    nlinarith
  unfold idx
  have := Nat.mul_le_mul_right (order w) a
  nlinarith

def present (w : Input) (x : Label w) := x.val < order w

def link (w : Input) (x y : Label w) :=
  present w x ∧ present w y ∧ w.get matrix (idx w x y) = 1

noncomputable def board (w : Input) := Board.reset (univ.filter (present w)) (link w)

lemma present_ok {x : ∀ w, Label w} (h : domain.Value x) :
    Test (fun w => present w (x w)) := Easy.lt h order_ok

lemma board_ok : domain.Recorded board := by
  unfold board
  apply env.reset
  · exact fun _ hx => (present_ok hx).congr fun _ => (mem_filter_univ _).symm
  intro _ hx _ hy
  exact (present_ok hx).both ((present_ok hy).both
    ((Easy.vector matrix rfl (index_ok hx hy) (fun _ => index_lt _ _ _)).eq (.const 1)))

noncomputable def candidates (w : Input) (i : ℕ) : Finset Palette :=
  univ.filter fun c => ∃ x y : Label w, present w x ∧ present w y ∧
    idx w x y = i ∧ env.solve w (board w) (name x y) = c

noncomputable def answer (w : Input) (i : ℕ) := (Domain.pickColor (candidates w i)).val

lemma answer_ok : Reads answer := by
  intro i hi _
  have s : Fixed (fun w => candidates w (i w)) := by
    apply Fixed.finiteSet
    intro c
    unfold candidates
    simp only [mem_filter_univ]
    apply domain.existsQ
    intro _ x
    apply domain.existsQ
    intro _ y
    have a := board_ok.solve env _ (env.order.name env.toRoom x y)
    exact (present_ok x).both ((present_ok y).both (((index_ok x y).eq hi).both (a c)))
  exact (s.map Domain.pickColor).val

lemma output_at (w : Input) (x y : Label w) (a : present w x) (d : present w y) :
    answer w (idx w x y) = (env.solve w (board w) (name x y)).val := by
  have inj (u v : Label w) (hv : present w v) (e : idx w u v = idx w x y) :
      u = x ∧ v = y := by
    have hr (j k : Label w) (hk : present w k) :
        idx w j k / order w = j.val ∧ idx w j k % order w = k.val := by
      have h : 0 < order w := Nat.zero_lt_of_lt (show k.val < order w from hk)
      rw [idx,add_comm,mul_comm j.val, Nat.add_mul_div_left _ _ h,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,Nat.div_eq_of_lt hk,zero_add]
      exact ⟨rfl,rfl⟩
    have k := hr u v hv
    rw [e] at k
    exact ⟨Fin.ext (k.1.symm.trans (hr x y d).1),Fin.ext (k.2.symm.trans (hr x y d).2)⟩
  have eq : candidates w (idx w x y) = {env.solve w (board w) (name x y)} := by
    ext c
    rw [candidates,mem_filter_univ,mem_singleton]
    constructor
    · rintro ⟨u,v,_,hv,e,g⟩
      obtain ⟨rfl,rfl⟩ := inj _ _ hv e
      exact g.symm
    rintro rfl
    exact ⟨x,y,a,d,rfl,rfl⟩
  rw [answer,eq,Domain.pick_single]

end ErdosNesetrilDelta4.RAM.Matrix
