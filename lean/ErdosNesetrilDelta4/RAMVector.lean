module

public import ErdosNesetrilDelta4.RAMScalar

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset Cost
open scoped Classical

/-- An array builder advances register one. All previously allocated cells
remain readable. -/
structure Front (k s : ℕ) (m n : Mem) : Prop where
  le : m 1 ≤ n 1
  keep : ∀ i, i ≠ 1 → i < k ∨ (s ≤ i ∧ i < m 1) → n i = m i

def Written (m : Mem) (base count : ℕ) (f : ℕ → ℕ) :=
  ∀ j < count, m (base+j) = f j

variable {k l s i : ℕ} {m n t : Mem} {S T : Finset Key} {w : Input} {ρ : Layout}

lemma Frame.front (h : Frame k s m n) (hk : 1 < k) : Front k s m n :=
  ⟨(h.reg hk).ge,fun i _ hi => h i hi⟩

lemma Front.trans (h : Front k s m n) (g : Front k s n t) : Front k s m t := by
  refine ⟨h.le.trans g.le,?_⟩
  intro j hj hp
  exact (g.keep _ hj (hp.imp_right fun a => ⟨a.1,a.2.trans_le h.le⟩)).trans (h.keep _ hj hp)

lemma Front.narrow (h : Front l s m n) (hk : k ≤ l) : Front k s m n :=
  ⟨h.le,fun i hi hj => h.keep i hi (hj.imp_left fun he => he.trans_le hk)⟩

lemma Front.preserve (h : Front k s m n) (f : Free ρ k) (sep : k ≤ s) (hm : Matches S s w m ρ) :
    Matches S s w n ρ := by
  have hk := f.1
  refine ⟨(h.keep _ (by decide : 0 ≠ 1) (.inl (by omega))).trans hm.size,hm.space.trans h.le,?_⟩
  intro x hx
  have he := hm.values x hx
  unfold Stores at he ⊢
  rw [h.keep _ (by have := (f.2 x).1; omega) (.inl (f.2 x).2)]
  split at he
  · rename_i hb
    rw [ite_eq_left hb]
    refine ⟨he.1,he.2.1.trans h.le,fun j hj => ?_⟩
    have := he.1
    have := he.2.1
    have hs := hm.space
    have hp := he.2.2 j hj
    have hn : m (ρ x) + j ≠ 1 := by
      by_contra heq
      have h1 := he.1
      omega
    exact (h.keep _ hn (.inr (by omega))).trans hp
  rename_i hb
  rwa [ite_eq_right hb]

lemma Matches.insertKey {x : Key} {v : ℕ → ℕ} (h : Matches (S.erase x) s w m ρ)
    (hx : Stores s (w.bind x v) m (Function.update ρ x k) x) :
    Matches S s (w.bind x v) m (Function.update ρ x k) := by
  refine ⟨h.size,h.space,?_⟩
  intro y hy
  by_cases he : y = x
  · subst y
    exact hx
  have val := h.values y (mem_erase.mpr ⟨he,hy⟩)
  simpa only [Stores,Input.bind,Input.get,Function.update_of_ne he] using val

lemma Free.bind (h : Free ρ k) (x : Key) : Free (Function.update ρ x k) (k+1) := by
  refine ⟨h.more.1,?_⟩
  intro y
  by_cases he : y = x
  · rw [he,Function.update_self]
    exact ⟨h.1,Nat.lt_succ_self _⟩
  rw [Function.update_of_ne he]
  exact h.more.2 y

def emitRow (k : ℕ) (p : Block) : Block :=
  ((Block.copy k 0).seq (Block.unit (.zero (k+1)))).seq
    (Block.loop k ((((p.seq (Block.unit (.store 1 (k+2)))).seq (Block.unit (.inc 1))).seq
      (Block.unit (.inc (k+1)))).seq (Block.unit (.dec k))))

/-- A scalar body is evaluated once for each offset. The output prefix
occupies [start,start+j) during the j-th call. -/
lemma emitRow_runs {p : Block} {N b : ℕ} {g : ℕ → ℕ}
    (hk : 1 < k) (hs : k+2 < s) (hz : s ≤ m 1) (hn : m 0 = N)
    (eval : ∀ t, Front k s m t → t (k+1) < N →
      ∃ u, p.Runs t u b ∧ Frame (k+2) s t u ∧ u (k+2) = g (t (k+1))) :
    ∃ n, (emitRow k p).Runs m n (3+(N*(b+4+2)+1)) ∧ Front k s m n ∧
      n 1 = m 1 + N ∧ Written n (m 1) N g := by
  let I := fun i (u : Mem) => Front k s m u ∧ u k = i ∧ u (k+1)+i = N ∧
    u 1 = m 1 + u (k+1) ∧ Written u (m 1) (u (k+1)) g
  let start := put (put m k N) (k+1) 0
  have setup : ((Block.copy k 0).seq (Block.unit (.zero (k+1)))).Runs m start 3 := by
    have h := (Block.copy_runs m (show k ≠ 0 by omega)).seq (Block.zero _ (k+1))
    rw [hn] at h
    exact h
  have init : I N start := by
    refine ⟨((Frame.scratch m le_rfl (show k < s by omega) N).trans
      (Frame.scratch _ (Nat.le_succ _) (by omega) _) hk).front hk,?_,?_,?_,?_⟩
    · unfold start; rw [put_ne (by omega : k ≠ k+1),put_eq]
    · unfold start; rw [put_eq,zero_add]
    · unfold start; rw [put_eq,put_ne (by omega : 1 ≠ k+1),put_ne hk.ne,add_zero]
    · unfold start; rw [put_eq]; exact fun _ h => (Nat.not_lt_zero _ h).elim
  let q := (((p.seq (Block.unit (.store 1 (k+2)))).seq (Block.unit (.inc 1))).seq
      (Block.unit (.inc (k+1)))).seq (Block.unit (.dec k))
  have stepI (i : ℕ) (t : Mem) (h : I (i+1) t) : ∃ v, q.Runs t v (b+4) ∧ I i v := by
    obtain ⟨hf,hk',hj,ht,hw⟩ := h
    obtain ⟨u,hu,fu,eu⟩ := eval t hf (by omega)
    have e₁ := fu.reg (show 1 < k+2 by omega)
    have ej := fu.reg (show k+1 < k+2 by omega)
    have ek := fu.reg (show k < k+2 by omega)
    have large : k+2 < t 1 := hs.trans_le (hz.trans hf.le)
    have path := (((hu.seq (Block.store _ 1 (k+2))).seq (Block.inc _ 1)).seq
        (Block.inc _ (k+1))).seq (Block.dec _ k)
    rw [e₁,eu,put_ne (show 1 ≠ t 1 by omega),e₁,
      put_ne (show k+1 ≠ 1 by omega),put_ne (show k+1 ≠ t 1 by omega),ej,
      put_ne (show k ≠ k+1 by omega),put_ne hk.ne',put_ne (show k ≠ t 1 by omega),ek,hk',
      Nat.add_sub_cancel] at path
    refine ⟨_,path,?_,put_eq _ _ _,?_,?_,?_⟩
    · apply hf.trans
      refine ⟨?_,?_⟩
      · rw [put_ne hk.ne,put_ne (by omega : 1 ≠ k+1),put_eq]; omega
      intro z hne hr
      rw [put_ne (by omega : z ≠ k),put_ne (by omega : z ≠ k+1),put_ne hne,
        put_ne (by omega : z ≠ t 1)]
      exact fu _ (by omega)
    · rw [put_ne (by omega : k+1 ≠ k),put_eq]; omega
    · rw [put_ne hk.ne,put_ne (by omega : 1 ≠ k+1),put_eq,put_ne (by omega : k+1 ≠ k),put_eq]; omega
    intro z hz'
    rw [put_ne (by omega : k+1 ≠ k),put_eq] at hz'
    rw [put_ne (by omega : m 1+z ≠ k),put_ne (by omega : m 1+z ≠ k+1),
      put_ne (by omega : m 1+z ≠ 1)]
    by_cases he : z = t (k+1)
    · rw [he,← ht,put_eq]
    rw [put_ne (by omega : m 1+z ≠ t 1),fu _ (.inr (by omega))]
    exact hw z (by omega)
  obtain ⟨t,hr,hf,_,hj,he,hw⟩ := Block.countdown (i := k) I
    (fun _ _ h => by rw [h.2.1]) stepI init
  rw [add_zero] at hj
  rw [hj] at he hw
  exact ⟨t,setup.seq hr,hf,he,hw⟩

end ErdosNesetrilDelta4.RAM
