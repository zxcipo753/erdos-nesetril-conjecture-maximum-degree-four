module

public import ErdosNesetrilDelta4.RAMCost

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset Cost
open scoped Classical

abbrev Key := (ℕ → Bool) × Bool
abbrev Layout := Key → ℕ

/-- A virtual input contains bounded scalars and vectors. Only finitely
many names are used by any one block. The second component of a name
distinguishes a vector pointer from a scalar. -/
structure Input where
  N : ℕ
  data : Key → ℕ → ℕ
  floor : 256 ≤ N

lemma Input.two (w : Input) : 2 ≤ w.N := (by decide : 2 ≤ 256).trans w.floor

lemma Input.pos (w : Input) : 0 < w.N := Nat.lt_of_lt_of_le (by decide : 0 < 2) w.two

def Input.get (w : Input) (x : Key) (i : ℕ) := min w.N (w.data x i)
noncomputable def Input.bind (w : Input) (x : Key) (f : ℕ → ℕ) : Input :=
  ⟨w.N,Function.update w.data x f,w.floor⟩

def Agrees (S : Finset Key) (v w : Input) : Prop :=
  v.N = w.N ∧ ∀ x ∈ S, v.get x = w.get x

def Stores (s : ℕ) (w : Input) (m : Mem) (ρ : Layout) (x : Key) : Prop :=
  if x.2 then s ≤ m (ρ x) ∧ m (ρ x) + w.N ≤ m 1 ∧
    ∀ j < w.N, m (m (ρ x) + j) = w.get x j
  else m (ρ x) = w.get x 0

structure Matches (S : Finset Key) (s : ℕ) (w : Input) (m : Mem) (ρ : Layout) : Prop where
  size : m 0 = w.N
  space : s ≤ m 1
  values : ∀ x ∈ S, Stores s w m ρ x

def Free (ρ : Layout) (k : ℕ) := 1 < k ∧ ∀ x, 2 ≤ ρ x ∧ ρ x < k

variable {S T : Finset Key} {m n : Mem} {w : Input} {s k : ℕ} {ρ : Layout}

lemma Matches.sub (h : Matches S s w m ρ) (ht : T ⊆ S) : Matches T s w m ρ :=
  ⟨h.size,h.space,fun x hx => h.values x (ht hx)⟩

lemma Matches.keep (h : Matches S s w m ρ) (f : Free ρ k) (hn : Frame k s m n) :
    Matches S s w n ρ := by
  have h1 := hn.reg f.1
  refine ⟨(hn.reg (Nat.zero_lt_of_lt f.1)).trans h.size,by rw [h1]; exact h.space,?_⟩
  intro x hx
  have he := h.values x hx
  unfold Stores at he ⊢
  rw [hn.reg (f.2 x).2,h1]
  split at he
  · rename_i hb
    rw [ite_eq_left hb]
    refine ⟨he.1,he.2.1,fun j hj => ?_⟩
    have := he.1
    have := he.2.1
    exact (hn _ (.inr (by omega))).trans (he.2.2 j hj)
  rename_i hb
  rw [ite_eq_right hb]
  exact he

/-- An expression returns one scalar in k, its first free register. It
preserves the caller's live registers and array prefix. The same program
works for every larger separation s between registers and arrays. -/
def Realizes (S : Finset Key) (f : Input → ℕ) : Prop :=
  ∀ (ρ : Layout) (k : ℕ), Free ρ k →
    ∃ (p : Block) (b : Cost) (limit : ℕ), k < limit ∧
    ∀ (s : ℕ), limit ≤ s → ∀ w m, Matches S s w m ρ →
      ∃ n, p.Runs m n (b w.N) ∧ Frame k s m n ∧ n k = f w

def Easy (f : Input → ℕ) : Prop :=
  (∃ c : Cost, ∀ w, f w ≤ c w.N) ∧
  ∃ S : Finset Key, (∀ v w, Agrees S v w → f v = f w) ∧ Realizes S f

lemma Free.more (h : Free ρ k) : Free ρ (k+1) :=
  ⟨Nat.lt_succ_of_lt h.1,fun x => ⟨(h.2 x).1,Nat.lt_succ_of_lt (h.2 x).2⟩⟩

lemma Agrees.sub {v : Input} (h : Agrees S v w) (ht : T ⊆ S) : Agrees T v w :=
  ⟨h.1,fun x hx => h.2 x (ht hx)⟩

namespace Easy

variable {f g h : Input → ℕ}

lemma congr (hf : Easy f) (e : ∀ w, f w = g w) : Easy g := funext e ▸ hf

lemma const (a : ℕ) : Easy (fun _ => a) := by
  refine ⟨⟨num a,fun _ => le_rfl⟩,∅,fun _ _ _ => rfl,?_⟩
  intro ρ k _
  refine ⟨Block.literal k a,num (a+1),k+1,by omega,?_⟩
  intro s hs w m _
  exact ⟨_,Block.literal_runs m _ _,Frame.scratch m le_rfl hs _,put_eq _ _ _⟩

lemma inputSize : Easy Input.N := by
  refine ⟨⟨size,fun _ => le_rfl⟩,∅,fun _ _ h => h.1,?_⟩
  intro ρ k free
  refine ⟨Block.copy k 0,num 2,k+1,by omega,?_⟩
  intro s hs w m hm
  exact ⟨_,Block.copy_runs m (show k ≠ 0 from (Nat.zero_lt_of_lt free.1).ne'),
    Frame.scratch m le_rfl hs _,(put_eq _ _ _).trans hm.size⟩

lemma scalar (x : Key) (hx : x.2 = false) : Easy (fun w => w.get x 0) := by
  refine ⟨⟨size,fun _ => min_le_left _ _⟩,{x},fun v w h =>
    congrFun (h.2 x (mem_singleton_self _)) 0,?_⟩
  intro ρ k free
  refine ⟨Block.copy k (ρ x),num (ρ x + 2),k+1,by omega,?_⟩
  intro s hs w m hm
  have he := hm.values x (mem_singleton_self _)
  simp only [Stores,hx,Bool.false_eq_true,ite_false] at he
  exact ⟨_,Block.copy_runs m (free.2 x).2.ne',Frame.scratch m le_rfl hs _,
    (put_eq _ _ _).trans he⟩

lemma arith (hf : Easy f) (hg : Easy g) (up : Bool) :
    Easy (fun w => Block.shift up (f w) (g w)) := by
  obtain ⟨⟨a,ha⟩,S,hs,hf⟩ := hf
  obtain ⟨⟨b,hb⟩,T,ht,hg⟩ := hg
  refine ⟨⟨a+b,fun w => ?_⟩,S ∪ T,fun v w h => ?_,?_⟩
  · have := ha w
    have := hb w
    dsimp only
    rw [add_eval]
    unfold Block.shift
    split <;> omega
  · dsimp only
    rw [hs v w (h.sub subset_union_left),ht v w (h.sub subset_union_right)]
  intro ρ k fr
  obtain ⟨p,c,l,hl,hp⟩ := hf ρ k fr
  obtain ⟨q,d,r,hr,hq⟩ := hg ρ (k+1) fr.more
  refine ⟨(p.seq q).seq (Block.drain up k (k+1)),c+d+(num 4*b+num 1),max l r,by omega,?_⟩
  intro s sz w m hm
  obtain ⟨m₁,h₁,t₁,e₁⟩ := hp s (by omega) w m (hm.sub subset_union_left)
  obtain ⟨m₂,h₂,t₂,e₂⟩ := hq s (by omega) w m₁ ((hm.keep fr t₁).sub subset_union_right)
  have h := (h₁.seq h₂).seq (Block.drain_runs up m₂ (show k ≠ k+1 by omega))
  rw [t₂.reg (Nat.lt_succ_self k),e₁,e₂] at h
  refine ⟨_,h.weaken ?_,?_,put_eq _ _ _⟩
  · have := hb w
    simp only [add_eval,mul_eval,num_eval]
    omega
  have f₂ := t₁.trans (t₂.narrow (Nat.le_succ _)) fr.1
  exact (f₂.trans (Frame.scratch _ (Nat.le_succ _) (by omega) _) fr.1).trans
    (Frame.scratch _ le_rfl (by omega) _) fr.1

lemma add (hf : Easy f) (hg : Easy g) : Easy (fun w => f w + g w) := hf.arith hg true
lemma sub (hf : Easy f) (hg : Easy g) : Easy (fun w => f w - g w) := hf.arith hg false

lemma select (hf : Easy f) (hg : Easy g) (hh : Easy h) :
    Easy (fun w => if f w = 0 then g w else h w) := by
  obtain ⟨_,S,hs,hf⟩ := hf
  obtain ⟨⟨a,ha⟩,T,ht,hg⟩ := hg
  obtain ⟨⟨b,hb⟩,U,hu,hh⟩ := hh
  refine ⟨⟨a+b,fun w => ?_⟩,S ∪ (T ∪ U),fun v w e => ?_,?_⟩
  · have := ha w
    have := hb w
    dsimp only
    rw [add_eval]
    split <;> omega
  · have t := e.sub (show T ∪ U ⊆ S ∪ (T ∪ U) from subset_union_right)
    simp only [hs v w (e.sub subset_union_left),ht v w (t.sub subset_union_left),
      hu v w (t.sub subset_union_right)]
  intro ρ k fr
  obtain ⟨p,c,l,_,hp⟩ := hf ρ k fr
  obtain ⟨q,d,r,_,hq⟩ := hg ρ k fr
  obtain ⟨z,e,u,_,hz⟩ := hh ρ k fr
  refine ⟨p.seq (Block.cond k q z),c+(d+e+num 2),k+1+l+r+u,by omega,?_⟩
  intro s sz w m hm
  obtain ⟨n,hn,tn,en⟩ := hp s (by omega) w m (hm.sub subset_union_left)
  have ht' : Matches (T ∪ U) s w n ρ := (hm.keep fr tn).sub subset_union_right
  by_cases he : f w = 0
  · obtain ⟨y,hy,ty,ey⟩ := hq s (by omega) w n (ht'.sub subset_union_left)
    refine ⟨_,(hn.seq (hy.onZero z (en.trans he))).weaken ?_,tn.trans ty fr.1,?_⟩
    · simp only [add_eval,num_eval]; omega
    dsimp only
    rw [ite_eq_left he,ey]
  obtain ⟨y,hy,ty,ey⟩ := hz s (by omega) w n (ht'.sub subset_union_right)
  have nz : n k ≠ 0 := fun h' => he (en.symm.trans h')
  refine ⟨_,(hn.seq (hy.onPos q nz)).weaken ?_,tn.trans ty fr.1,?_⟩
  · simp only [add_eval,num_eval]; omega
  dsimp only
  rw [ite_eq_right he,ey]

end Easy
end ErdosNesetrilDelta4.RAM
