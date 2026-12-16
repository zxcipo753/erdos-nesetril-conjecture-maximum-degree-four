module

public import ErdosNesetrilDelta4.RAMSet

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open SimpleGraph Finset
open scoped Classical

lemma Easy.half {f : Input → ℕ} (hf : Easy f) (hb : ∀ w, f w / 2 ≤ w.N) :
    Easy (fun w => f w / 2) := by
  refine (Easy.count (P := fun w i => 2*(i+1) ≤ f w) inputSize (fun _ => le_rfl)
    (fun _ hi => ((const 2).mul (hi.add (.const 1))).le hf)).congr ?_
  intro w
  have eq : (range w.N).filter (fun i => 2*(i+1) ≤ f w) = range (f w / 2) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    have := hb w
    omega
  rw [eq,card_range]

namespace Domain

variable {W : Input → Type*} (D : Domain W)

/-- Store the two lifts consecutively. -/
def double (hh : ∀ w, 2*D.width w ≤ w.N) : Domain (fun w => W w × Fin 2) where
  width := fun w => 2*D.width w
  pos := fun w => by have := D.pos w; omega
  size := (Easy.const 2).mul D.size
  bound := hh
  key w x := 2*D.key w x.1 + x.2.val
  get w i := (D.get w (i/2),⟨i%2,by omega⟩)
  lt := fun w x => by have := D.lt w x.1; omega
  roundtrip := by
    rintro w ⟨x,y⟩
    exact Prod.ext (by
      change D.get w ((2*D.key w x + y.val)/2) = x
      rw [show (2*D.key w x + y.val)/2 = D.key w x by omega,D.roundtrip])
      (Fin.ext (by change (2*D.key w x + y.val)%2 = y.val; omega))
  index := by
    intro w i hi
    change 2*D.key w (D.get w (i/2)) + i%2 = i
    rw [D.index _ _ (by omega)]
    omega

variable {D} {x : ∀ w, W w} {S : ∀ w, Finset (W w)} {H : ∀ w, SimpleGraph (W w)}
  {hh : ∀ w, 2*D.width w ≤ w.N}

lemma fst {z : ∀ w, W w × Fin 2} (h : (D.double hh).Value z) :
    D.Value (fun w => (z w).1) := by
  change Easy (fun w => 2*D.key w (z w).1 + (z w).2.val) at h
  refine (h.half (fun w => by have := D.lt w (z w).1; have := D.bound w; omega)).congr ?_
  intro w
  dsimp only
  omega

lemma snd {z : ∀ w, W w × Fin 2} (h : (D.double hh).Value z) :
    Easy (fun w => (z w).2.val) := by
  have k := fst h
  change Easy (fun w => 2*D.key w (z w).1 + (z w).2.val) at h
  exact (h.sub ((Easy.const 2).mul k)).congr (fun _ => by dsimp only; omega)

lemma liftZero (hh : ∀ w, 2*D.width w ≤ w.N) (h : D.Value x) :
    (D.double hh).Value (fun w => (x w,0)) :=
  ((Easy.const 2).mul h).add (.const 0)

lemma liftEdges (hh : ∀ w, 2*D.width w ≤ w.N) (g : D.Edges H) :
    (D.double hh).Edges (fun w => Search.doubleCover (H w)) := by
  intro x hx y hy
  refine ((g _ (fst hx) _ (fst hy)).both ((snd hx).eq (snd hy)).neg).congr ?_
  intro w
  change _ ↔ (H w).Adj _ _ ∧ (x w).2 ≠ (y w).2
  simp only [Fin.val_inj]

lemma liftSet (hh : ∀ w, 2*D.width w ≤ w.N) (h : D.SetOf S) :
    (D.double hh).SetOf (fun w => S w ×ˢ univ) :=
  fun z hz => (h _ (fst hz)).congr fun w => by dsimp only; rw [mem_product,and_iff_left (mem_univ _)]

variable [∀ w, Fintype (W w)] [∀ w, LinearOrder (W w)] [∀ w, DecidableRel (H w).Adj]

def Ordered (D : Domain W) : Prop :=
  ∀ w (u v : W w), u ≤ v ↔ D.key w u ≤ D.key w v

lemma SetOf.minimum (h : D.SetOf S) (order : D.Ordered) (d : D.Value x) :
    D.Value (fun w => if hs : (S w).Nonempty then (S w).min' hs else x w) := by
  apply D.key_of_unique
  intro z hz
  have ne := D.existsQ h
  have lo := D.allQ (P := fun w y => y ∈ S w → D.key w (z w) ≤ D.key w y)
    (fun _ hy => (h _ hy).imp (Easy.le hz hy))
  refine (((h _ hz).both lo).either (ne.neg.both (D.eq hz d))).congr ?_
  intro w
  dsimp only
  by_cases hs : (S w).Nonempty
  · rw [dite_eq_left hs]
    constructor
    · rintro (⟨hm,hle⟩|⟨hn,_⟩)
      · exact le_antisymm ((order w _ _).mpr (hle _ (min'_mem _ hs))) (min'_le _ _ hm)
      exact (hn hs).elim
    intro he
    rw [he]
    exact .inl ⟨min'_mem _ hs,fun y hy => (order w _ _).mp (min'_le _ _ hy)⟩
  rw [dite_eq_right hs]
  exact ⟨fun g => (g.resolve_left fun hg => hs ⟨_,hg.1⟩).2,fun he => .inr ⟨hs,he⟩⟩

lemma SetOf.parity (h : D.SetOf S) (order : D.Ordered)
    (hh : ∀ w, 2*D.width w ≤ w.N) (g : D.Edges H) (hx : D.Value x) :
    Easy (fun w => (Search.parity (H w) (S w) (x w)).val) := by
  have pi : D.Value (fun w => Search.pivot (H w) (S w) (x w)) :=
    (h.flood g hx).minimum order hx
  have r := (liftSet hh h).flood (liftEdges hh g) (liftZero hh pi)
  have t := r _ (liftZero hh hx)
  refine (t.choose (Easy.const 0) (Easy.const 1)).congr ?_
  intro w
  unfold Search.parity
  dsimp only
  split <;> rfl

lemma SetOf.bip (h : D.SetOf S) (order : D.Ordered)
    (hh : ∀ w, 2*D.width w ≤ w.N) (g : D.Edges H) :
    Test (fun w => BipartiteOn (H w) (S w)) := by
  let P := fun (w : Input) (i j : W w) => i ∈ S w → j ∈ S w → (H w).Adj i j →
    (Search.parity (H w) (S w) i).val ≠ (Search.parity (H w) (S w) j).val
  have main : Test (fun w => ∀ i j, P w i j) := by
    apply D.allQ
    intro i hi
    apply D.allQ
    intro j hj
    exact (h i hi).imp ((h j hj).imp ((g i hi j hj).imp
      ((h.parity order hh g hi).eq (h.parity order hh g hj)).neg))
  refine main.congr ?_
  intro w
  rw [← Search.bipTest_iff,Search.bipTest]
  simp only [decide_eq_true_eq,P]
  exact ⟨fun hp i hi j hj hAdj hEq => hp i j hi hj hAdj (congrArg Fin.val hEq),
    fun hp i j hi hj hAdj => Fin.val_ne_of_ne (hp i hi j hj hAdj)⟩

end Domain
end ErdosNesetrilDelta4.RAM
