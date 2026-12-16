module

public import ErdosNesetrilDelta4.RAMRepeat

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset Cost
open scoped Classical

/-- Recover the binding for the previous generation from a pointer.
An array is only read at indices strictly below the input width. -/
lemma snapshot_key {x : Key} (hx : x.2 = true) {w : Input} {S : Finset Key}
    {k s : ℕ} {ρ : Layout} {m : Mem} {v : Vector}
    (h : Matches (S.erase x) s w m ρ) (hs : Snapshot k s w.N m v)
    (hv : ∀ i < w.N, v i ≤ w.N) :
    Matches S s (w.bind x v) m (Function.update ρ x (k+2)) := by
  apply h.insertKey
  rw [Stores,ite_eq_left hx,Function.update_self]
  refine ⟨hs.1,hs.2.1,fun j hj => ?_⟩
  simp only [Input.bind,Input.get,Function.update_self,min_eq_right (hv j hj)]
  exact hs.2.2 j hj

lemma recursor {x : Key} (hx : x.2 = true) {a : Input → ℕ} {V : Input → ℕ → Vector}
    {nextV : Input → Vector} {out : Input → ℕ} {z : Input → ℕ}
    {S T U W : Finset Key} {A : Cost}
    (clock : Realizes S a) (bound : ∀ w, a w ≤ A w.N)
    (base : Builds T (fun w => V w 0)) (stepV : Builds U nextV) (last : Realizes W out)
    (small : ∀ w j, j ≤ a w → ∀ i < w.N, V w j i ≤ w.N)
    (advance : ∀ w j, j < a w → ∀ i < w.N, nextV (w.bind x (V w j)) i = V w (j+1) i)
    (finish : ∀ w, out (w.bind x (V w (a w))) = z w) :
    Realizes (S ∪ T ∪ (U.erase x ∪ W.erase x)) z := by
  intro ρ k fr
  have hk := fr.1
  let σ := Function.update ρ x (k+2)
  have free : Free σ (k+3) := fr.more.more.bind x
  obtain ⟨c,C,l₁,_,hc⟩ := clock ρ (k+1) fr.more
  obtain ⟨p,P,l₂,_,hp⟩ := base ρ (k+2) fr.more.more
  obtain ⟨q,Q,l₃,_,hq⟩ := stepV σ (k+4) free.more
  obtain ⟨d,D,l₄,_,hd⟩ := last σ (k+3) free
  let cost := num 3 + C + P + num (k+2) +
    (A*(num 3+Q+num (k+3+2)+num 1+num 2)+num 1) + D + num (k+2+(k+3+2))
  refine ⟨repeatCode k c p q d,cost,k+5+l₁+l₂+l₃+l₄,by omega,?_⟩
  intro s hsz w m hm
  let m₀ := put m k (m 1)
  have hf₀ : Frame k s m m₀ := Frame.scratch _ le_rfl (by omega) _
  have f₀ := hm.keep fr hf₀
  have fc := f₀.sub (show S ⊆ S ∪ T ∪ (U.erase x ∪ W.erase x) from
    subset_union_left.trans subset_union_left)
  obtain ⟨u,hu,fu,eu⟩ := hc s (by omega) w m₀ fc
  have f₁ := f₀.keep fr.more fu
  obtain ⟨v,hv,fv,ev,wv⟩ := hp s (by omega) w u
    ((f₁.sub subset_union_left).sub subset_union_right)
  let t := put v (k+2) (v k)
  have setup := (((Block.copy_runs m hk.ne').seq hu).seq hv).seq
    (Block.copy_runs v (show k+2 ≠ k by omega))
  have ft : Frame (k+2) s v t := Frame.scratch _ le_rfl (by omega) _
  have ft' : Front (k+1) s m₀ t :=
    ((fu.front fr.more.1).trans (fv.narrow (by omega))).trans
      ((ft.front (by omega)).narrow (by omega))
  have f₂ := ft'.preserve fr.more (by omega) f₀
  have hz : u 1 = m 1 := (fu.reg (by omega)).trans (hf₀.reg hk)
  have ek : v k = u 1 := by
    rw [fv.keep _ hk.ne' (.inl (by omega)),fu.reg (by omega : k < k+1),hz]
    exact put_eq _ _ _
  have eclock : t (k+1) = a w := by
    rw [ft.reg (by omega : k+1 < k+2),fv.keep _ (by omega : k+1 ≠ 1) (.inl (by omega)),eu]
  have sn : Snapshot k s w.N t (V w 0) := by
    unfold Snapshot t
    rw [put_eq,ek,put_ne (by omega : 1 ≠ k+2),ev]
    refine ⟨f₁.space,le_rfl,?_⟩
    intro j hj
    rw [put_ne (show u 1+j ≠ k+2 by have := f₁.space; omega)]
    exact wv _ hj
  have stepJ (j : ℕ) (hj : j < a w) (y : Mem) (fy : Front (k+1) s t y)
      (sy : Snapshot k s w.N y (V w j)) :
      ∃ n, q.Runs y n (Q w.N) ∧ Front (k+4) s y n ∧
        n 1 = y 1 + w.N ∧ Written n (y 1) w.N (V w (j+1)) := by
    have my := fy.preserve fr.more (by omega) f₂
    have old : Matches (U.erase x) s w y ρ :=
      (my.sub subset_union_right).sub subset_union_left
    obtain ⟨n,hn,fn,en,wn⟩ := hq s (by omega) _ _
      (snapshot_key hx old sy (small w j hj.le))
    exact ⟨n,hn,fn,en,fun i hi => (wn i hi).trans (advance w j hj i hi)⟩
  obtain ⟨y,hy,fy,sy⟩ := repeat_loop hk (by omega) f₂.space sn eclock stepJ
  have my := fy.preserve fr.more (by omega) f₂
  have old : Matches (W.erase x) s w y ρ :=
    (my.sub subset_union_right).sub subset_union_right
  obtain ⟨o,ho,fo,eo⟩ := hd s (by omega) _ _ (snapshot_key hx old sy (small w _ le_rfl))
  have front := (ft'.trans fy).trans ((fo.front free.1).narrow (by omega))
  have eu' : m₀ k = m₀ 1 := by unfold m₀; rw [put_eq,put_ne hk.ne]
  obtain ⟨n,hn,fn,en⟩ := restore hk (by omega) front eu'
  refine ⟨n,?_,hf₀.trans fn hk,en.trans (eo.trans (finish w))⟩
  have path := ((setup.seq hy).seq ho).seq hn
  apply path.weaken
  change 3+C w.N+P w.N+(k+2)+(a w*((3+Q w.N+(k+3+2)+1)+2)+1)+D w.N+
    (k+2+(k+3+2)) ≤ cost w.N
  unfold cost
  simp only [add_eval,num_eval,mul_eval]
  gcongr
  exact bound w

end ErdosNesetrilDelta4.RAM
