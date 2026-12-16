module

public import ErdosNesetrilDelta4.RAMArray
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

/-- Polynomial majorants, with the constant term valid also at input size zero. -/
structure Cost where
  eval : ℕ → ℕ
  poly : ∃ A k : ℕ, ∀ n, eval n ≤ A * (n+1)^k

namespace Cost

instance : CoeFun Cost (fun _ => ℕ → ℕ) := ⟨eval⟩

def num (k : ℕ) : Cost := ⟨fun _ => k, k,0,fun n => by simp⟩
def size : Cost := ⟨id,1,1,fun n => by simp⟩

instance : Add Cost where
  add p q := ⟨fun n => p n + q n,by
    obtain ⟨A,k,hp⟩ := p.poly
    obtain ⟨B,l,hq⟩ := q.poly
    refine ⟨A+B,k+l,fun n => ?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add ((hp n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by omega)))) ((hq n).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))⟩

instance : Mul Cost where
  mul p q := ⟨fun n => p n * q n,by
    obtain ⟨A,k,hp⟩ := p.poly
    obtain ⟨B,l,hq⟩ := q.poly
    refine ⟨A*B,k+l,fun n => ?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul (hp n) (hq n)⟩

def comp (p q : Cost) : Cost :=
  ⟨fun n => p (q n),by
    obtain ⟨A,k,hp⟩ := p.poly
    obtain ⟨B,l,hq⟩ := (q+num 1).poly
    refine ⟨A*B^k,l*k,fun n => ?_⟩
    rw [pow_mul,mul_assoc,← mul_pow]
    exact (hp _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hq n) _))⟩

@[simp] lemma add_eval (p q : Cost) (n : ℕ) : (p+q) n = p n + q n := rfl
@[simp] lemma mul_eval (p q : Cost) (n : ℕ) : (p*q) n = p n * q n := rfl
@[simp] lemma num_eval (b n : ℕ) : (num b) n = b := rfl
@[simp] lemma size_eval (n : ℕ) : size n = n := rfl

end Cost

/-- Scratch registers start at k. Permanent arrays start at s. Register
one points just past the last live array. All calls restore this frontier. -/
def Frame (k s : ℕ) (m n : Mem) : Prop :=
  ∀ i, i < k ∨ (s ≤ i ∧ i < m 1) → n i = m i

namespace Frame

variable {k l s i : ℕ} {m n t : Mem}

lemma refl (k s : ℕ) (m : Mem) : Frame k s m m := fun _ _ => rfl

lemma trans (h : Frame k s m n) (g : Frame k s n t) (hk : 1 < k) : Frame k s m t := by
  have he := h 1 (.inl hk)
  intro i hi
  exact (g i (by rw [he]; exact hi)).trans (h i hi)

lemma narrow (h : Frame l s m n) (hk : k ≤ l) : Frame k s m n :=
  fun i hi => h i (hi.imp_left fun he => he.trans_le hk)

lemma reg (h : Frame k s m n) (hi : i < k) : n i = m i := h i (.inl hi)

lemma scratch (m : Mem) (hi : k ≤ i) (hs : i < s) (v : ℕ) : Frame k s m (put m i v) :=
  fun _ hj => put_ne (by omega) _ _

lemma beyond (m : Mem) (hs : k ≤ m 1) (hi : m 1 ≤ i) (v : ℕ) : Frame k s m (put m i v) :=
  fun _ hj => put_ne (by omega) _ _

end Frame

/-- A block on a family of inputs. The bound and emitted code may depend
on the family but never on a particular member. -/
def Compiles {I : Type*} (size : I → ℕ) (start : I → Mem) (post : I → Mem → Prop) : Prop :=
  ∃ p : Block, ∃ b : Cost, ∀ x, ∃ m, p.Runs (start x) m (b (size x)) ∧ post x m

theorem Compiles.program {I : Type*} {size : I → ℕ} {start : I → Mem}
    {post : I → Mem → Prop} (h : Compiles size start post) :
    ∃ P : Program, ∃ A k : ℕ, ∀ x, ∃ t ≤ A * (size x + 1)^k,
      let out := run P t ⟨0,start x⟩
      P.length ≤ out.pc ∧ post x out.mem := by
  obtain ⟨p,b,hb⟩ := h
  obtain ⟨A,k,hk⟩ := b.poly
  refine ⟨p.emit 0,A,k,fun x => ?_⟩
  obtain ⟨m,hr,hm⟩ := hb x
  obtain ⟨t,ht,he⟩ := hr.finish
  refine ⟨t,ht.trans (hk _),?_⟩
  rw [he]
  exact ⟨le_rfl,hm⟩

end ErdosNesetrilDelta4.RAM
