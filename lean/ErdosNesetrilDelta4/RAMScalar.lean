module

public import ErdosNesetrilDelta4.RAMScope

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Easy

open Finset Cost
open scoped Classical

variable {f g : Input → ℕ}

lemma mul (hf : Easy f) (hg : Easy g) : Easy (fun w => f w * g w) := by
  obtain ⟨⟨a,ha⟩,S,hs,hf⟩ := hf
  obtain ⟨⟨b,hb⟩,T,ht,hg⟩ := hg
  refine ⟨⟨a*b,fun w => Nat.mul_le_mul (ha w) (hb w)⟩,S ∪ T,fun v w h => ?_,?_⟩
  · dsimp only
    rw [hs v w (h.sub subset_union_left),ht v w (h.sub subset_union_right)]
  intro ρ k fr
  obtain ⟨p,c,l,_,hp⟩ := hf ρ (k+1) fr.more
  obtain ⟨q,d,r,_,hq⟩ := hg ρ (k+2) fr.more.more
  let z := Block.madd k (k+2) (k+1) (k+3)
  refine ⟨(((Block.unit (.zero k)).seq p).seq q).seq z,
    num 1+c+d+(a*(num (k+8)+num 4*b)+num 1),k+4+l+r,by omega,?_⟩
  intro s sz w m hm
  have t₀ : Frame k s m (put m k 0) := Frame.scratch m le_rfl (by omega) _
  have m₀ := hm.keep fr t₀
  obtain ⟨m₁,h₁,t₁,e₁⟩ := hp s (by omega) w _ (m₀.sub subset_union_left)
  obtain ⟨m₂,h₂,t₂,e₂⟩ := hq s (by omega) w _ ((m₀.keep fr.more t₁).sub subset_union_right)
  obtain ⟨n,hn,en,_,fn⟩ := Block.madd_runs (i := k) (j := k+2) (k := k+1) (t := k+3) m₂
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h₀ : m₂ k = 0 := by rw [t₂.reg (by omega : k < k+2),t₁.reg (Nat.lt_succ_self k),put_eq]
  have he : m₂ (k+1) = f w := (t₂.reg (Nat.lt_succ_self _)).trans e₁
  rw [h₀,zero_add,e₂,he] at en
  rw [e₂,he] at hn
  refine ⟨_,((((Block.zero m k).seq h₁).seq h₂).seq hn).weaken ?_,?_,en⟩
  · have hu : f w * (1+(k+2+2+(4*g w+1))+2) ≤ a w.N * (k+8+4*b w.N) :=
      Nat.mul_le_mul (ha w) (by have := hb w; omega)
    simp only [add_eval,mul_eval,num_eval]
    omega
  have h₃ := (t₀.trans (t₁.narrow (by omega)) fr.1).trans (t₂.narrow (by omega)) fr.1
  refine h₃.trans ?_ fr.1
  exact fun i hi => fn i (by omega) (by omega) (by omega)

lemma vector (x : Key) (hx : x.2 = true) (hf : Easy f) (hi : ∀ w, f w < w.N) :
    Easy (fun w => w.get x (f w)) := by
  obtain ⟨_,S,hs,hf⟩ := hf
  refine ⟨⟨size,fun _ => min_le_left _ _⟩,insert x S,fun v w h => ?_,?_⟩
  · dsimp only
    rw [hs v w (h.sub (subset_insert _ _)),h.2 x (mem_insert_self _ _)]
  intro ρ k fr
  obtain ⟨p,c,l,_,hp⟩ := hf ρ k fr
  refine ⟨(p.seq (Block.read (k+1) (ρ x) k)).seq (Block.copy k (k+1)),
    c+num (ρ x+2*k+10)+num 4*size,k+3+l,by omega,?_⟩
  intro s sz w m hm
  obtain ⟨n,hn,tn,en⟩ := hp s (by omega) w _ (hm.sub (subset_insert _ _))
  have he := (hm.keep fr tn).values x (mem_insert_self _ _)
  rw [Stores,ite_eq_left hx] at he
  have hr := Block.read_runs n ((fr.2 x).2.trans (Nat.lt_succ_self k)) (Nat.lt_succ_self k)
    (show k+1+1 < n (ρ x) by have := he.1; omega)
  rw [en,he.2.2 _ (hi w)] at hr
  have path := (hn.seq hr).seq (Block.copy_runs _ (show k ≠ k+1 by omega))
  rw [put_eq] at path
  refine ⟨_,path.weaken ?_,?_,put_eq _ _ _⟩
  · have := hi w
    simp only [add_eval,mul_eval,num_eval,size_eval]
    omega
  exact ((tn.trans (Frame.scratch _ (by omega) (by omega) _) fr.1).trans
    (Frame.scratch _ (by omega) (by omega) _) fr.1).trans
    (Frame.scratch _ le_rfl (by omega) _) fr.1

lemma clipped (hf : Easy f) : Easy (fun w => min w.N (f w)) :=
  (inputSize.sub (inputSize.sub hf)).congr (fun _ => by omega)

lemma index (hf : Easy f) : Easy (fun w => if f w < w.N then f w else 0) := by
  refine ((inputSize.sub hf).select (const 0) hf).congr ?_
  intro w
  split_ifs <;> omega

end ErdosNesetrilDelta4.RAM.Easy
