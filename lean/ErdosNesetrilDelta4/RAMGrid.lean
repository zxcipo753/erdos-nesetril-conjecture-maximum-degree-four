module

public import ErdosNesetrilDelta4.RAMInsertion
public import ErdosNesetrilDelta4.HostSolver

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset
open scoped Classical

variable {W : Input → Type*} (D : Domain W)

/-- Reserve enough space for the double cover and all snapshots on the
pair universe, including pairs currently not representing a site. -/
structure Room (D : Domain W) : Prop where
  space : ∀ w, 64 * (D.width w * D.width w + 1)^2 ≤ w.N
  clock : ∀ w, (2 * D.width w + 1)^3 ≤ w.N

variable {D} (r : D.Room)

lemma Room.gridBound (h : D.Room) (w : Input) : D.width w * D.width w ≤ w.N := by
  have e := h.space w
  generalize D.width w * D.width w = n at *
  nlinarith

lemma Room.store (h : D.Room) (w : Input) : 32 * (D.width w + 1)^2 ≤ w.N := by
  have a : D.width w ≤ D.width w * D.width w :=
    Nat.le_mul_of_pos_right _ (D.pos w)
  exact le_trans (Nat.mul_le_mul (by decide : 32 ≤ 64)
    (Nat.pow_le_pow_left (Nat.succ_le_succ a) _)) (h.space w)

def Room.grid (h : D.Room) : Domain (fun w => W w × W w) where
  width w := D.width w * D.width w
  pos w := Nat.mul_pos (D.pos w) (D.pos w)
  size := D.size.mul D.size
  bound := h.gridBound
  key w p := D.key w p.2 + D.width w * D.key w p.1
  get w j := (D.get w (j / D.width w),D.get w (j % D.width w))
  lt := by
    intro w p
    have := D.lt w p.2
    have k := Nat.mul_le_mul_left (D.width w) (D.lt w p.1)
    rw [Nat.mul_succ] at k
    omega
  roundtrip := by
    rintro w ⟨a,b⟩
    simp only [Nat.add_mul_div_left _ _ (D.pos w),Nat.div_eq_of_lt (D.lt w b),zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (D.lt w b),D.roundtrip]
  index := by
    intro w j hj
    rw [D.index w _ (Nat.mod_lt _ (D.pos w)),
      D.index w _ ((Nat.div_lt_iff_lt_mul (D.pos w)).mpr hj),Nat.mod_add_div]

lemma Room.pair (h : D.Room) {x y : ∀ w, W w} (hx : D.Value x) (hy : D.Value y) :
    h.grid.Value (fun w => (x w,y w)) := Easy.add hy (D.size.mul hx)

lemma Room.proj [∀ w, Fintype (W w)] (h : D.Room)
    {z : ∀ w, W w × W w} (hz : h.grid.Value z) :
    D.Value (fun w => (z w).1) ∧ D.Value (fun w => (z w).2) := by
  constructor
  · apply D.key_of_unique
    intro x hx
    exact (D.existsQ (P := fun w y => (x w,y) = z w)
      (fun _ hy => h.grid.eq (h.pair hx hy) hz)).congr
        fun w => by cases hzw : z w; simp [hzw]
  apply D.key_of_unique
  intro y hy
  exact (D.existsQ (P := fun w x => (x,y w) = z w)
    (fun _ hx => h.grid.eq (h.pair hx hy) hz)).congr
      fun w => by cases hzw : z w; simp [hzw]

variable [∀ w, LinearOrder (W w)]

lemma Ordered.le (h : D.Ordered) {x y : ∀ w, W w} (hx : D.Value x) (hy : D.Value y) :
    Test (fun w => x w ≤ y w) := (Easy.le hx hy).congr fun _ => (h _ _ _).symm

lemma Ordered.lt (h : D.Ordered) {x y : ∀ w, W w} (hx : D.Value x) (hy : D.Value y) :
    Test (fun w => x w < y w) := (h.le hy hx).neg.congr fun _ => not_le

lemma Ordered.name (h : D.Ordered) (u : D.Room) {x y : ∀ w, W w} (hx : D.Value x)
    (hy : D.Value y) :
    u.grid.Value (fun w => (min (x w) (y w),max (x w) (y w))) := by
  simp only [min_def,max_def]
  exact u.pair (D.pick (h.le hx hy) hx hy) (D.pick (h.le hx hy) hy hx)

end ErdosNesetrilDelta4.RAM.Domain
