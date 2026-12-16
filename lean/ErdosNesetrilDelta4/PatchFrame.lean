module

public import ErdosNesetrilDelta4.TriangleStructure
public import ErdosNesetrilDelta4.Matching
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

def NoHubs [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2

def NoPatch (G : SimpleGraph V) : Prop :=
  ∀ v i j k, SquareLink G v i j → SquareLink G v i k → ¬ SquareLink G v j k

lemma link_square {v i j : V} (h : SquareLink G v i j) :
    ∃ z, Square G v i z j := by
  obtain ⟨hne,hi,hj,z,hz,hiz,hjz⟩ := h
  exact ⟨z,hi,hiz,hjz.symm,hj.symm,hz.symm,hne⟩

lemma no_triangle_edge {x y z : V} (h : ¬ TriangularVertex G x)
    (hy : G.Adj x y) (hz : G.Adj x z) : ¬G.Adj y z :=
  fun ha => h ⟨y,z,hy,hz,ha⟩

namespace Patch

/-- Index 0 is the root, 1 through 4 its neighbors. The extra common
neighbor of rows other than i has index i+4. -/
def arc (i j : Fin 8) : Prop :=
  (i = 0 ∧ 1 ≤ j.val ∧ j.val ≤ 4) ∨
  (1 ≤ i.val ∧ i.val ≤ 3 ∧ 5 ≤ j.val ∧ i.val + 4 ≠ j.val)

def linked (i j : Fin 8) : Prop := arc i j ∨ arc j i

instance (i j : Fin 8) : Decidable (linked i j) := by
  unfold linked arc
  infer_instance

structure Frame (G : SimpleGraph V) (p : Fin 8 → V) : Prop where
  inj : Function.Injective p
  edges : ∀ i j, linked i j → G.Adj (p i) (p j)
  exactOnSix : ∀ i j, i ≠ 4 → j ≠ 4 → G.Adj (p i) (p j) → linked i j

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma no_third (h : NoHubs G) {v z a b c : V} (hvz : v ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (ha' : G.Adj z a) (hb' : G.Adj z b) : ¬ G.Adj z c := by
  intro hc'
  have hm (w : V) (hw : G.Adj v w) (hw' : G.Adj z w) :
      w ∈ G.neighborFinset v ∩ G.neighborFinset z :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw,(G.mem_neighborFinset _ _).mpr hw'⟩
  have hsub : {a,b,c} ⊆ G.neighborFinset v ∩ G.neighborFinset z :=
    insert_subset (hm a ha ha') (insert_subset (hm b hb hb') (singleton_subset_iff.mpr (hm c hc hc')))
  have hle := (card_le_card hsub).trans (h _ _ hvz)
  rw [card_triple_eq_three_iff.mpr ⟨hab,hac,hbc⟩] at hle
  omega

/-- A triangle of the square graph supplies exactly the eight distinct
vertices used in the patch. The fourth neighbor need not be on a square. -/
lemma frame_of_links {U : Finset G.edgeSet} (act : Active G U) (hr : ∀ v, G.degree v = 4)
    (h : NoHubs G) {v a b c : V} (h₁ : SquareLink G v a b)
    (h₂ : SquareLink G v a c) (h₃ : SquareLink G v b c) :
    ∃ p : Fin 8 → V, Frame G p ∧ p 0 = v ∧
      ∀ w, G.Adj v w → ∃ i : Fin 4, p ⟨i.val+1,by omega⟩ = w := by
  have h4 : ∀ i, G.degree i ≤ 4 := fun i => (hr i).le
  obtain ⟨z,hz⟩ := link_square h₁
  obtain ⟨y,hy⟩ := link_square h₂
  obtain ⟨x,hx⟩ := link_square h₃
  have hva := hz.uv
  have hvb := hx.uv
  have hvc := hy.zu.symm
  have hab := h₁.1
  have hac := h₂.1
  have hbc := h₃.1
  have hsub : {a,b,c} ⊆ G.neighborFinset v := by
    simp [insert_subset_iff,hva,hvb,hvc]
  have hlt : ({a,b,c} : Finset V).card < (G.neighborFinset v).card := by
    rw [card_triple_eq_three_iff.mpr ⟨hab,hac,hbc⟩,card_neighborFinset_eq_degree,hr]
    decide
  obtain ⟨d,hd,hd'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hvd := (G.mem_neighborFinset _ _).mp hd
  have all : G.neighborFinset v = {d,a,b,c} := by
    refine (eq_of_subset_of_card_le (insert_subset hd hsub) ?_).symm
    rw [card_insert_of_notMem hd',card_triple_eq_three_iff.mpr ⟨hab,hac,hbc⟩,
      card_neighborFinset_eq_degree,hr]
  have nv := act.squares_avoid h4 hx
  have na := act.squares_avoid h4 hz.next
  have nb := act.squares_avoid h4 hx.next
  have nc := act.squares_avoid h4 hx.reverse.next
  have hbx := hx.vw
  have hcx := hx.wz.symm
  have hay := hy.vw
  have hcy := hy.wz.symm
  have haz := hz.vw
  have hbz := hz.wz.symm
  have hxa := no_third h hx.uw hbc hab.symm hac.symm hvb hvc hva hbx.symm hcx.symm
  have hyb := no_third h hy.uw hac hab hbc.symm hva hvc hvb hay.symm hcy.symm
  have hzc := no_third h hz.uw hab hac hbc hva hvb hvc haz.symm hbz.symm
  have hxy : x ≠ y := fun e => hxa (e.symm ▸ hay.symm)
  have hxz : x ≠ z := fun e => hxa (e.symm ▸ haz.symm)
  have hyz : y ≠ z := fun e => hyb (e.symm ▸ hbz.symm)
  have hvx : ¬G.Adj v x := no_triangle_edge nb hvb.symm hbx
  have hvy : ¬G.Adj v y := no_triangle_edge na hva.symm hay
  have hvz : ¬G.Adj v z := no_triangle_edge na hva.symm haz
  have hxn := hx.uw
  have hyn := hy.uw
  have hzn := hz.uw
  have hnab := no_triangle_edge nv hva hvb
  have hnac := no_triangle_edge nv hva hvc
  have hnbc := no_triangle_edge nv hvb hvc
  have hnxy := no_triangle_edge nc hcx hcy
  have hnxz := no_triangle_edge nb hbx hbz
  have hnyz := no_triangle_edge na hay haz
  have rev (i j : V) (he : G.Adj i j) := he.symm
  have irr (i : V) := G.irrefl (v := i)
  let p : Fin 8 → V := ![v,a,b,c,d,x,y,z]
  have hf : Frame G p := by
    constructor
    · intro i j
      simp only [mem_insert,mem_singleton] at hd'
      fin_cases i <;> fin_cases j <;> simp [p] <;> grind
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [linked,arc,p] <;> grind
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [linked,arc,p] <;> grind
  refine ⟨p,hf,rfl,?_⟩
  intro w hw
  have hw' := (G.mem_neighborFinset _ _).mpr hw
  rw [all] at hw'
  simp only [mem_insert,mem_singleton] at hw'
  rcases hw' with rfl | rfl | rfl | rfl
  · exact ⟨3,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

end Patch

end ErdosNesetrilDelta4
