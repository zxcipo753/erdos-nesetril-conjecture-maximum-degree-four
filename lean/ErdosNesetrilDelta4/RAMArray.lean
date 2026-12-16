module

public import ErdosNesetrilDelta4.RAMCounter

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Block

variable {i j k r t z : ℕ}

/-- The output pointer is i and the disposable counter is i+1. -/
def address (i j k : ℕ) : Block :=
  (copy i j).seq (arithmetic true i k (i+1))

lemma address_runs (m : Mem) (hj : j < i) (hk : k < i) :
    (address i j k).Runs m (put (put m (i+1) 0) i (m j + m k))
      (j+2+(k+2+(4*m k+1))) := by
  have h := (copy_runs m (show i ≠ j by omega)).seq
    (arithmetic_runs true _ (show i ≠ i+1 by omega) (show k ≠ i+1 by omega))
  rw [put_eq,put_ne hk.ne,commute _ (show i ≠ i+1 by omega),put_twice] at h
  exact h

def read (i j k : ℕ) := (address i j k).seq (unit (.load i i))
def write (i j k r : ℕ) := (address i j k).seq (unit (.store i r))

lemma read_runs (m : Mem) (hj : j < i) (hk : k < i) (hz : i+1 < m j) :
    (read i j k).Runs m (put (put m (i+1) 0) i (m (m j + m k)))
      (j+2+(k+2+(4*m k+1))+1) := by
  have h := (address_runs m hj hk).seq (load _ i i)
  rw [put_eq,put_ne (show m j + m k ≠ i by omega),
    put_ne (show m j + m k ≠ i+1 by omega),put_twice] at h
  exact h

lemma write_runs (m : Mem) (hj : j < i) (hk : k < i) (hr : r < i) :
    (write i j k r).Runs m
      (put (put (put m (i+1) 0) i (m j + m k)) (m j + m k) (m r))
      (j+2+(k+2+(4*m k+1))+1) := by
  have h := (address_runs m hj hk).seq (store _ i r)
  rw [put_eq,put_ne hr.ne,put_ne (show r ≠ i+1 by omega)] at h
  exact h

def madd (i j k t : ℕ) :=
  loop k ((unit (.dec k)).seq (arithmetic true i j t))

/-- Accumulate a product while preserving the stride. The only changed
registers are the destination, iteration count and scratch counter. -/
lemma madd_runs (m : Mem) (hij : i ≠ j) (hik : i ≠ k) (hit : i ≠ t)
    (hjk : j ≠ k) (hjt : j ≠ t) (hkt : k ≠ t) :
    ∃ n, (madd i j k t).Runs m n (m k * (1+(j+2+(4*m j+1))+2)+1) ∧
      n i = m i + m k * m j ∧ n k = 0 ∧
      ∀ z, z ≠ i → z ≠ k → z ≠ t → n z = m z := by
  let I := fun s (n : Mem) => n k = s ∧ n i + s*m j = m i + m k*m j ∧
    ∀ z, z ≠ i → z ≠ k → z ≠ t → n z = m z
  have start : I (m k) m := ⟨rfl,rfl,fun _ _ _ _ => rfl⟩
  have go (s : ℕ) (n : Mem) (hn : I (s+1) n) :
      ∃ u, ((unit (.dec k)).seq (arithmetic true i j t)).Runs n u
        (1+(j+2+(4*m j+1))) ∧ I s u := by
    have hj := hn.2.2 j hij.symm hjk hjt
    have h := (dec n k).seq (arithmetic_runs true _ hit hjt)
    rw [put_ne hik,put_ne hjk,hn.1,Nat.add_sub_cancel,hj] at h
    refine ⟨_,h,?_,?_,?_⟩
    · rw [put_ne hik.symm,put_ne hkt,put_eq]
    · have he := hn.2.1
      rw [Nat.succ_mul] at he
      rw [put_eq]
      change n i + m j + s*m j = _
      omega
    intro x hx hy hz
    rw [put_ne hx,put_ne hz,put_ne hy]
    exact hn.2.2 x hx hy hz
  obtain ⟨n,h,hz,he,hf⟩ := countdown (i := k) I (fun s n hn => by rw [hn.1]) go start
  rw [zero_mul,add_zero] at he
  exact ⟨n,h,he,hz,hf⟩

end ErdosNesetrilDelta4.RAM.Block

namespace ErdosNesetrilDelta4.RAM

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (f : V ≃ Fin (Fintype.card V))

lemma cell_bounds (a b : V) :
    1 ≤ cell f a b ∧ cell f a b ≤ Fintype.card V * Fintype.card V := by
  have h := Nat.mul_le_mul_right (Fintype.card V) (f a).isLt
  rw [Nat.succ_mul] at h
  unfold cell
  omega

lemma cell_decode (a b : V) :
    (cell f a b - 1) / Fintype.card V = (f a).val ∧
    (cell f a b - 1) % Fintype.card V = (f b).val := by
  have hp : 0 < Fintype.card V := Nat.zero_lt_of_lt (f a).isLt
  have he : cell f a b - 1 = (f b).val + Fintype.card V * (f a).val := by
    unfold cell
    rw [Nat.mul_comm]
    omega
  rw [he,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (f b).isLt,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (f b).isLt]
  exact ⟨rfl,rfl⟩

lemma cell_injective : Function.Injective (fun p : V × V => cell f p.1 p.2) := by
  intro p q he
  have hp := cell_decode f p.1 p.2
  change cell f p.1 p.2 = cell f q.1 q.2 at he
  rw [he] at hp
  have hq := cell_decode f q.1 q.2
  exact Prod.ext (f.injective (Fin.ext (hp.1.symm.trans hq.1)))
    (f.injective (Fin.ext (hp.2.symm.trans hq.2)))

lemma input_bit (a b : V) :
    (initial G f).mem (cell f a b) = if G.Adj a b then 1 else 0 := by
  have hn := (cell_bounds f a b).1
  obtain ⟨hi,hj⟩ := cell_decode f a b
  simp only [initial,ite_eq_right (show cell f a b ≠ 0 by omega)]
  simp only [hi,hj,dite_eq_left (f a).isLt,dite_eq_left (f b).isLt,Fin.eta,Equiv.symm_apply_apply]

lemma bit_bound (i : ℕ) (hi : 0 < i) : (initial G f).mem i ≤ 1 := by
  simp only [initial,ite_eq_right hi.ne']
  split <;> first | omega | split <;> first | omega | split <;> omega

end ErdosNesetrilDelta4.RAM
