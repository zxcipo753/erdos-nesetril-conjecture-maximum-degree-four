module

public import ErdosNesetrilDelta4.RAMFresh

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset Cost
open scoped Classical

/-- The input pointer remains valid until the whole next generation has
been emitted. The temporary pointer is advanced only at the loop boundary. -/
def repeatBody (k : ℕ) (p : Block) :=
  (((Block.copy (k+3) 1).seq p).seq (Block.copy (k+2) (k+3))).seq (Block.unit (.dec (k+1)))

def repeatCode (k : ℕ) (clock init body finish : Block) :=
  ((((((Block.copy k 1).seq clock).seq init).seq (Block.copy (k+2) k)).seq
    (Block.loop (k+1) (repeatBody k body))).seq finish).seq ((Block.copy 1 k).seq (Block.copy k (k+3)))

def Snapshot (k s N : ℕ) (u : Mem) (v : Vector) : Prop :=
  s ≤ u (k+2) ∧ u (k+2)+N ≤ u 1 ∧ Written u (u (k+2)) N v

variable {k s N : ℕ} {m : Mem} {F : ℕ → Vector}

lemma repeat_step {p : Block} {b : ℕ} (hk : 1 < k) (hs : k+4 < s)
    {u : Mem} (hu : s ≤ u 1) {y : Vector}
    (go : ∀ t, Frame (k+3) s u t → t (k+3) = u 1 →
      ∃ n, p.Runs t n b ∧ Front (k+4) s t n ∧
        n 1 = t 1 + N ∧ Written n (t 1) N y) :
    ∃ v, (repeatBody k p).Runs u v (3+b+(k+3+2)+1) ∧ Front (k+1) s u v ∧
      v (k+1) = u (k+1)-1 ∧ v (k+2) = u 1 ∧ v 1 = u 1 + N ∧ Written v (u 1) N y
      := by
  let t := put u (k+3) (u 1)
  have ht : Frame (k+3) s u t := Frame.scratch _ le_rfl (by omega) _
  obtain ⟨n,hn,hf,he,hw⟩ := go t ht (put_eq _ _ _)
  have en : n (k+3) = u 1 :=
    (hf.keep _ (by omega : k+3 ≠ 1) (.inl (by omega))).trans (put_eq _ _ _)
  have ec : n (k+1) = u (k+1) :=
    (hf.keep _ (by omega : k+1 ≠ 1) (.inl (by omega))).trans (ht.reg (by omega))
  rw [ht.reg (by omega : 1 < k+3)] at he hw
  have path := (((Block.copy_runs u (show k+3 ≠ 1 by omega)).seq hn).seq
    (Block.copy_runs _ (show k+2 ≠ k+3 by omega))).seq (Block.dec _ (k+1))
  rw [en,put_ne (show k+1 ≠ k+2 by omega),ec] at path
  refine ⟨_,path,?_,put_eq _ _ _,?_,?_,?_⟩
  · have h₀ := (ht.front (by omega)).trans (hf.narrow (by omega))
    have h₁ := h₀.narrow (show k+1 ≤ k+3 by omega)
    exact (h₁.trans ((Frame.scratch _ (show k+1 ≤ k+2 by omega)
      (by omega : k+2 < s) _).front (by omega))).trans
        ((Frame.scratch _ le_rfl (by omega) _).front (by omega))
  · rw [put_ne (show k+2 ≠ k+1 by omega),put_eq]
  · rw [put_ne (show 1 ≠ k+1 by omega),put_ne (show 1 ≠ k+2 by omega),he]
  intro j hj
  rw [put_ne (by omega : u 1+j ≠ k+1),put_ne (by omega : u 1+j ≠ k+2)]
  exact hw j hj

lemma repeat_loop {p : Block} {b a : ℕ} (hk : 1 < k) (hs : k+4 < s) (hz : s ≤ m 1)
    (start : Snapshot k s N m (F 0)) (clock : m (k+1) = a)
    (go : ∀ j < a, ∀ t, Front (k+1) s m t → Snapshot k s N t (F j) →
      ∃ n, p.Runs t n b ∧ Front (k+4) s t n ∧
        n 1 = t 1 + N ∧ Written n (t 1) N (F (j+1))) :
    ∃ v, (Block.loop (k+1) (repeatBody k p)).Runs m v (a*((3+b+(k+3+2)+1)+2)+1) ∧
      Front (k+1) s m v ∧ Snapshot k s N v (F a) := by
  let I := fun i (t : Mem) => Front (k+1) s m t ∧ t (k+1) = i ∧
    i ≤ a ∧ Snapshot k s N t (F (a-i))
  have init : I a m := by
    refine ⟨(Frame.refl _ _ _).front (by omega),clock,le_rfl,?_⟩
    rwa [Nat.sub_self]
  have stepI (i : ℕ) (u : Mem) (h : I (i+1) u) :
      ∃ v, (repeatBody k p).Runs u v (3+b+(k+3+2)+1) ∧ I i v := by
    obtain ⟨fu,ec,hi,hx,hy,hw⟩ := h
    have hu := hz.trans fu.le
    have nextTable (t : Mem) (hf : Frame (k+3) s u t) (_ : t (k+3) = u 1) :
        ∃ n, p.Runs t n b ∧ Front (k+4) s t n ∧
          n 1 = t 1 + N ∧ Written n (t 1) N (F (a-i)) := by
      rw [show a-i = a-(i+1)+1 by omega]
      apply go _ (by omega) _ (fu.trans ((hf.narrow (by omega)).front (by omega)))
      unfold Snapshot
      rw [hf.reg (by omega : k+2 < k+3),hf.reg (by omega : 1 < k+3)]
      exact ⟨hx,hy,fun j hj => (hf _ (.inr (by omega))).trans (hw j hj)⟩
    obtain ⟨v,hv,fv,ev,ey,en,ew⟩ := repeat_step hk hs hu nextTable
    refine ⟨v,hv,fu.trans fv,by omega,by omega,?_⟩
    unfold Snapshot
    rw [ey,en]
    exact ⟨hu,le_rfl,ew⟩
  obtain ⟨v,hv,hf,_,_,he⟩ := Block.countdown (i := k+1) I
    (fun _ _ h => by rw [h.2.1]) stepI init
  rw [Nat.sub_zero] at he
  exact ⟨v,hv,hf,he⟩

/-- The output expression is evaluated with the final table still live.
The caller's frontier and all caller-owned cells are then restored. -/
lemma restore {u : Mem} (hk : 1 < k) (hs : k+3 < s)
    (hf : Front (k+1) s m u) (base : m k = m 1) :
    ∃ n, ((Block.copy 1 k).seq (Block.copy k (k+3))).Runs u n (k+2+(k+3+2)) ∧
      Frame k s m n ∧ n k = u (k+3) := by
  have h := (Block.copy_runs u hk.ne).seq
    (Block.copy_runs _ (show k ≠ k+3 by omega))
  rw [put_ne (show k+3 ≠ 1 by omega)] at h
  refine ⟨_,h,?_,put_eq _ _ _⟩
  intro i hi
  rw [put_ne (by omega : i ≠ k)]
  by_cases he : i = 1
  · subst i
    rw [put_eq,hf.keep _ hk.ne' (.inl (Nat.lt_succ_self k)),base]
  rw [put_ne he]
  exact hf.keep _ he (by omega)

end ErdosNesetrilDelta4.RAM
