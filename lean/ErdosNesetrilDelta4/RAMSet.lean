module

public import ErdosNesetrilDelta4.RAMDomain

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset SimpleGraph
open scoped Classical

variable {W : Input → Type*} {D : Domain W} {S T : ∀ w, Finset (W w)}
  {x y : ∀ w, W w} {P : ∀ w, W w → Prop}

lemma SetOf.transport (h : D.SetOf S) (he : ∀ w, S w = T w) : D.SetOf T := funext he ▸ h

lemma SetOf.union (h : D.SetOf S) (g : D.SetOf T) [∀ w, DecidableEq (W w)] :
    D.SetOf (fun w => S w ∪ T w) :=
  fun i hi => ((h i hi).either (g i hi)).congr fun _ => mem_union.symm

lemma SetOf.inter (h : D.SetOf S) (g : D.SetOf T) [∀ w, DecidableEq (W w)] :
    D.SetOf (fun w => S w ∩ T w) :=
  fun i hi => ((h i hi).both (g i hi)).congr fun _ => mem_inter.symm

lemma SetOf.filter (h : D.SetOf S) (g : D.Query P) [∀ w, DecidablePred (P w)] :
    D.SetOf (fun w => (S w).filter (P w)) :=
  fun i hi => ((h i hi).both (g i hi)).congr fun _ => mem_filter.symm

lemma SetOf.erase (h : D.SetOf S) (g : D.Value x) [∀ w, DecidableEq (W w)] :
    D.SetOf (fun w => (S w).erase (x w)) :=
  fun i hi => ((D.eq hi g).neg.both (h i hi)).congr fun _ => mem_erase.symm

lemma SetOf.insert (h : D.SetOf S) (g : D.Value x) [∀ w, DecidableEq (W w)] :
    D.SetOf (fun w => insert (x w) (S w)) :=
  fun i hi => ((D.eq hi g).either (h i hi)).congr fun _ => mem_insert.symm

lemma SetOf.disj (h : D.SetOf S) (g : D.SetOf T) :
    Test (fun w => Disjoint (S w) (T w)) := by
  refine (D.allQ (P := fun w i => i ∈ S w → i ∉ T w)
    (fun i hi => (h i hi).imp (g i hi).neg)).congr ?_
  intro w
  exact ⟨fun hh => disjoint_left.mpr fun {i} => hh i,
    fun hh _ hi => disjoint_left.mp hh hi⟩

lemma SetOf.eq (h : D.SetOf S) (g : D.SetOf T) : Test (fun w => S w = T w) :=
  (D.allQ (P := fun w i => i ∈ S w ↔ i ∈ T w)
    (fun i hi => (h i hi).iff (g i hi))).congr fun _ => Finset.ext_iff.symm

lemma SetOf.select {B : Input → Prop} [DecidablePred B] (h : D.SetOf S)
    (hb : Test B) (g : D.SetOf T) : D.SetOf (fun w => if B w then S w else T w) := by
  intro i hi
  refine (hb.choose (h i hi) (g i hi)).congr ?_
  intro w
  dsimp only
  split <;> rfl

lemma SetOf.empty (D : Domain W) : D.SetOf (fun _ => ∅) :=
  fun _ _ => (Test.constant False).congr fun _ => by simp

lemma SetOf.single (h : D.Value x) : D.SetOf (fun w => {x w}) :=
  fun _ hi => (D.eq hi h).congr fun _ => mem_singleton.symm

lemma SetOf.full [∀ w, Fintype (W w)] (D : Domain W) : D.SetOf (fun _ => univ) :=
  fun _ _ => (Test.constant True).congr fun _ => by simp

variable [∀ w, Fintype (W w)]

noncomputable def dump (D : Domain W) (w : Input) (A : Finset (W w)) (i : ℕ) : ℕ :=
  bit (i < D.width w ∧ D.get w i ∈ A)

noncomputable def recover (D : Domain W) (w : Input) (v : Vector) : Finset (W w) :=
  univ.filter fun x => v (D.key w x) = 1

lemma restore_set (D : Domain W) (w : Input) (A : Finset (W w)) :
    D.recover w (D.dump w A) = A := by
  ext i
  simp [recover,dump,bit,D.lt,D.roundtrip]

omit [∀ w, Fintype (W w)] in
lemma SetOf.dump (h : D.SetOf S) : Reads (fun w => D.dump w (S w)) := by
  intro i hi _
  have he := (hi.lt D.size).both (h _ (D.safe_ok hi))
  apply Test.congr he
  intro w
  unfold safe
  by_cases ht : i w < D.width w <;> simp [ht]

lemma read_set {F : Input → Vector} (D : Domain W) (h : Reads F) :
    D.SetOf (fun w => D.recover w (F w)) := by
  intro i hi
  exact ((h _ hi (fun w => (D.lt w _).trans_le (D.bound w))).eq (.const 1)).congr
    fun _ => by simp only [recover, mem_filter_univ]

theorem SetOf.iter {a : Input → ℕ} {G : ∀ w, Finset (W w) → Finset (W w)}
    (h : D.SetOf S) (ha : Easy a)
    (step : ∀ T, D.SetOf T → D.SetOf (fun w => G w (T w))) :
    D.SetOf (fun w => (G w)^[a w] (S w)) := by
  let V := fun w j => D.dump w ((G w)^[j] (S w))
  let F := fun w v => D.dump w (G w (D.recover w v))
  have hi : Reads (fun w => V w (a w)) := by
    apply Reads.iteration (V := V) (G := F) ha h.dump
    · exact fun _ hy => (step _ (D.read_set hy)).dump
    · intro w j
      simp only [V,F,restore_set,Function.iterate_succ_apply']
    · intro w j _ i _
      have := w.pos
      unfold V Domain.dump bit
      split <;> omega
    intro w j i hi
    have hn : ¬ i < D.width w := not_lt_of_ge ((D.bound w).trans hi)
    simp [V,Domain.dump,bit,hn]
  exact (D.read_set hi).transport fun _ => D.restore_set _ _

variable {H : ∀ w, SimpleGraph (W w)} [∀ w, DecidableRel (H w).Adj]

def Edges (D : Domain W) (H : ∀ w, SimpleGraph (W w)) : Prop :=
  D.Binary (fun w => (H w).Adj)

omit [∀ w, Fintype (W w)] in
lemma SetOf.filtered {S : ∀ w, Finset (W w)} (h : D.SetOf S) (p : D.Query P) :
    Test (fun w => ∃ x ∈ S w, P w x) :=
  D.existsQ (fun _ hi => (h _ hi).both (p _ hi))

lemma SetOf.flood [∀ w, DecidableEq (W w)] (h : D.SetOf S) (g : D.Edges H) (hx : D.Value x) :
    D.SetOf (fun w => Search.flood (H w) (S w) (x w)) := by
  apply SetOf.iter (G := fun w => Search.spread (H w) (S w)) (SetOf.single hx) (D.card h)
  intro T ht y hy
  refine ((ht _ hy).either ((h _ hy).both ?_)).congr (fun _ => Search.spread_iff.symm)
  exact D.existsQ (P := fun w z => z ∈ T w ∧ (H w).Adj z (y w))
    (fun _ hz => (ht _ hz).both (g _ hz _ hy))

end ErdosNesetrilDelta4.RAM.Domain
