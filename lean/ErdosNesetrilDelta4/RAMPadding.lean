module

public import ErdosNesetrilDelta4.RAMTrace

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Cost

def side (n : ℕ) := (n+1)*(n+1)+1
def pad (n : ℕ) := 64 * (side n * side n)

lemma pad_floor (n : ℕ) : 256 ≤ pad n := by
  have h : 2 ≤ side n := by unfold side; nlinarith
  unfold pad
  nlinarith

lemma pad_space (n : ℕ) : 64 * ((n+1)*(n+1)+1)^2 = pad n := by
  rw [pow_two]
  rfl

lemma pad_clock (n : ℕ) : (2*(n+1)+1)^3 ≤ pad n := by
  rw [← pad_space]
  ring_nf; omega

lemma pad_matrix (n : ℕ) : n*n ≤ pad n := by
  have h : n*n ≤ side n := by unfold side; nlinarith
  have hs : 1 ≤ side n := by unfold side; omega
  unfold pad
  nlinarith

lemma pad_large (n : ℕ) : n+1 ≤ pad n := by
  have h : n+1 ≤ side n := by unfold side; nlinarith
  unfold pad
  nlinarith

def padded : Cost :=
  let a := size + num 1
  let b := a*a+num 1
  num 64 * (b*b)

lemma padded_eval (n : ℕ) : padded n = pad n := rfl

lemma Easy.pad {f : Input → ℕ} (h : Easy f) : Easy (fun w => RAM.pad (f w)) := by
  have k := h.add (.const 1)
  have l := (k.mul k).add (.const 1)
  exact (Easy.const 64).mul (l.mul l)

def encoded (m : Mem) : Input :=
  ⟨pad (m 0),fun x i => if x.2 then m (i+1) else m 0,pad_floor _⟩

def layout (x : Key) : ℕ := if x.2 then 3 else 4

lemma layout_free : Free layout 6 := by
  refine ⟨by decide,fun x => ?_⟩
  unfold layout
  split <;> decide

namespace Block

def plusSquare (d i k : ℕ) :=
  ((literal i d).seq (copy 4 k)).seq (madd i k 4 5)

def KeepInput (m n : Mem) := ∀ x, x = 0 ∨ 5 < x → n x = m x

lemma KeepInput.trans {m n t : Mem} (h : KeepInput m n) (g : KeepInput n t) :
    KeepInput m t := fun _ hi => (g _ hi).trans (h _ hi)

lemma plusSquare_ok (m : Mem) {i k : ℕ} (d : ℕ) (hi : 1 ≤ i) (ui : i < 4)
    (hk : k < 4) (ne : i ≠ k) :
    ∃ n, (plusSquare d i k).Runs m n (d+1+(k+2)+(m k*(1+(k+2+(4*m k+1))+2)+1)) ∧
      n i = d + m k*m k ∧ KeepInput m n := by
  have a := (literal_runs m i d).seq (copy_runs _ (show 4 ≠ k by omega))
  rw [put_ne ne.symm] at a
  obtain ⟨n,b,e,_,f⟩ := madd_runs (i := i) (j := k) (k := 4) (t := 5)
    (put (put m i d) 4 (m k)) ne (by omega) (by omega) (by omega) (by omega) (by decide)
  rw [put_eq,put_ne (show k ≠ 4 by omega),put_ne ne.symm] at b
  rw [put_eq,put_ne (show i ≠ 4 by omega),put_eq,put_ne (show k ≠ 4 by omega),
    put_ne ne.symm] at e
  refine ⟨n,a.seq b,e,?_⟩
  intro x hx
  rw [f _ (by omega) (by omega) (by omega),put_ne (show x ≠ 4 by omega),
    put_ne (show x ≠ i by omega)]

def scale : Block := ((unit (.zero 2)).seq (literal 4 64)).seq (madd 2 3 4 5)

lemma scale_ok (m : Mem) :
    ∃ n, scale.Runs m n (1+65+(64*(1+(3+2+(4*m 3+1))+2)+1)) ∧
      n 2 = 64*m 3 ∧ KeepInput m n := by
  have a := (zero m 2).seq (literal_runs _ 4 64)
  obtain ⟨n,b,e,_,f⟩ := madd_runs (i := 2) (j := 3) (k := 4) (t := 5)
    (put (put m 2 0) 4 64) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simp only [put_eq,put_ne (by decide : 2 ≠ 4),put_ne (by decide : 3 ≠ 4),
    put_ne (by decide : 3 ≠ 2),zero_add] at b e
  refine ⟨n,a.seq b,e,?_⟩
  intro x hx
  rw [f _ (by omega) (by omega) (by omega),put_ne (show x ≠ 4 by omega),
    put_ne (show x ≠ 2 by omega)]

def allocate : Block :=
  ((((copy 3 0).seq (unit (.inc 3))).seq (plusSquare 1 2 3)).seq (plusSquare 0 3 2)).seq scale

def allocTime : Cost :=
  let a := Cost.size + num 1
  let b := a*a+num 1
  num 3+(num 7+(a*(num 9+num 4*a)+num 1))+
    (num 5+(b*(num 8+num 4*b)+num 1))+(num 66+(num 64*(num 9+num 4*(b*b))+num 1))

lemma allocate_ok (m : Mem) :
    ∃ n, allocate.Runs m n (allocTime (m 0)) ∧ n 2 = pad (m 0) ∧ KeepInput m n := by
  have a := (copy_runs m (show 3 ≠ 0 by decide)).seq (inc _ 3)
  rw [put_eq,put_twice] at a
  let t := put m 3 (m 0+1)
  have k : KeepInput m t := fun _ h => put_ne (by omega) _ _
  obtain ⟨u,hu,eu,ku⟩ := plusSquare_ok (i := 2) (k := 3) t 1
    (by decide) (by decide) (by decide) (by decide)
  have e : t 3 = m 0+1 := put_eq _ _ _
  rw [e] at hu eu
  have ev : u 2 = side (m 0) := by rw [eu,side,add_comm 1]
  obtain ⟨v,hv,eq,kv⟩ := plusSquare_ok (i := 3) (k := 2) u 0
    (by decide) (by decide) (by decide) (by decide)
  rw [ev] at hv eq
  rw [zero_add] at eq
  obtain ⟨n,hn,en,kn⟩ := scale_ok v
  rw [eq] at hn en
  refine ⟨n,(((a.seq hu).seq hv).seq hn).weaken ?_,en,((k.trans ku).trans kv).trans kn⟩
  simp only [allocTime,side,add_eval,num_eval,size_eval,mul_eval]
  ring_nf; exact le_rfl

end Block
end ErdosNesetrilDelta4.RAM
