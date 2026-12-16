module

public import ErdosNesetrilDelta4.RAMVector
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Finset Cost
open scoped Classical

abbrev Vector := ℕ → ℕ

/-- Pointwise access, uniformly for every computable in-range index. -/
def Reads (F : Input → Vector) : Prop :=
  ∀ i : Input → ℕ, Easy i → (∀ w, i w < w.N) → Easy (fun w => F w (i w))

def Builds (S : Finset Key) (F : Input → Vector) : Prop :=
  ∀ (ρ : Layout) (k : ℕ), Free ρ k →
    ∃ (p : Block) (b : Cost) (limit : ℕ), k < limit ∧
    ∀ s, limit ≤ s → ∀ w m, Matches S s w m ρ →
      ∃ n, p.Runs m n (b w.N) ∧ Front k s m n ∧
        n 1 = m 1 + w.N ∧ Written n (m 1) w.N (F w)

lemma Input.bind_agrees {S : Finset Key} (w : Input) {x : Key} (hx : x ∉ S) (v : Vector) :
    Agrees S (w.bind x v) w := by
  refine ⟨rfl,?_⟩
  intro y hy
  funext i
  have ne : y ≠ x := fun he => hx (he ▸ hy)
  simp only [Input.bind,Input.get,Function.update_of_ne ne]

lemma Input.get_bound (w : Input) (x : Key) (i : ℕ) : w.get x i ≤ w.N := min_le_left _ _

/-- Cantor diagonalization supplies a fresh name for a countable family
of finite supports. Physical register allocation still uses only naturals. -/
lemma fresh {α : Type} [Countable α] (T : α → Finset Key) (b : Bool) :
    ∃ x : Key, x.2 = b ∧ ∀ a, x ∉ T a := by
  let D := ⋃ a, (T a : Set Key)
  have hc : D.Countable := Set.countable_iUnion fun a => (T a).countable_toSet
  have he : (Prod.fst '' D).Countable := hc.image _
  have hn : Prod.fst '' D ≠ Set.univ := by
    intro h
    rw [h] at he
    obtain ⟨g,hg⟩ := he.exists_eq_range Set.univ_nonempty
    let d := fun i : ℕ => !(g i i)
    have hd : d ∈ Set.range g := hg ▸ Set.mem_univ d
    obtain ⟨i,hi⟩ := hd
    have q : g i i = !(g i i) := congrFun hi i
    cases h' : g i i <;> simp [h'] at q
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hn
  exact ⟨(x,b),rfl,fun a ha => hx ⟨(x,b),Set.mem_iUnion.mpr ⟨a,ha⟩,rfl⟩⟩

lemma Easy.support {f : Input → ℕ} (hf : Easy f) :
    ∃ S : Finset Key, ∀ v w, Agrees S v w → f v = f w := by
  obtain ⟨_,S,hs,_⟩ := hf
  exact ⟨S,hs⟩

lemma Reads.local_at {F : Input → Vector} (h : Reads F) (j : ℕ) :
    ∃ S : Finset Key, ∀ v w, Agrees S v w → j < w.N → F v j = F w j := by
  let i := fun w : Input => if j < w.N then j else 0
  have hi : Easy i := (Easy.const j).index
  obtain ⟨S,hs⟩ := (h i hi (fun w => by
    have := w.pos
    unfold i
    split <;> omega)).support
  refine ⟨S,fun v w he hj => ?_⟩
  have g := hs v w he
  simpa only [i,he.1,ite_eq_left hj] using g

lemma Reads.compile {F : Input → Vector} (h : Reads F) :
    ∃ S : Finset Key, Builds S F ∧
      ∀ v w, Agrees S v w → ∀ j < w.N, F v j = F w j := by
  choose T ht using h.local_at
  obtain ⟨x,hx,hn⟩ := fresh T false
  let i := fun w : Input => if w.get x 0 < w.N then w.get x 0 else 0
  have hi : Easy i := (Easy.scalar x hx).index
  obtain ⟨_,S,hs,hr⟩ := h i hi (fun w => by
    have := w.pos
    unfold i
    split <;> omega)
  have substIndex (w : Input) (j : ℕ) (hj : j < w.N) :
      F (w.bind x (fun _ => j)) (i (w.bind x (fun _ => j))) = F w j := by
    have he : i (w.bind x (fun _ => j)) = j := by
      simp only [i,Input.bind,Input.get,Function.update_self,min_eq_right hj.le,ite_eq_left hj]
    rw [he]
    exact ht j _ w (w.bind_agrees (hn j) _) hj
  refine ⟨S.erase x,?_,?_⟩
  · intro ρ k fr
    obtain ⟨p,b,l,hl,hp⟩ := hr _ _ (fr.more.bind x)
    refine ⟨emitRow k p,num 3 + (size*(b+num 4+num 2)+num 1),l+1,by omega,?_⟩
    intro s sz w m hm
    apply emitRow_runs fr.1 (by omega) hm.space hm.size
    intro t ft hj
    let w' := w.bind x (fun _ => t (k+1))
    have ht' : Matches S s w' t (Function.update ρ x (k+1)) := by
      apply (ft.preserve fr (by omega) hm).insertKey
      simp only [Stores,hx,Bool.false_eq_true,ite_false,Function.update_self,
        Input.get,Input.bind,min_eq_right hj.le]
    obtain ⟨u,hu,fu,eu⟩ := hp s (by omega) w' t ht'
    exact ⟨u,hu,fu,eu.trans (substIndex w _ hj)⟩
  intro v w ha j hj
  have hv := hj.trans_eq ha.1.symm
  rw [← substIndex v j hv,← substIndex w j hj]
  apply hs
  refine ⟨ha.1,?_⟩
  intro y hy
  by_cases he : y = x
  · subst y
    funext k
    simp only [Input.get,Input.bind,Function.update_self,ha.1]
  exact ((v.bind_agrees (S := S.erase x) (notMem_erase _ _) _).2 y
    (mem_erase.mpr ⟨he,hy⟩)).trans ((ha.2 y (mem_erase.mpr ⟨he,hy⟩)).trans
      ((w.bind_agrees (S := S.erase x) (notMem_erase _ _) _).2 y
        (mem_erase.mpr ⟨he,hy⟩)).symm)

end ErdosNesetrilDelta4.RAM
