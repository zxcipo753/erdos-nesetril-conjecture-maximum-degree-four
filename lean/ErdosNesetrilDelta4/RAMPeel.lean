module

public import ErdosNesetrilDelta4.RAMTerminal

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Board

open Finset SimpleGraph Construct
open scoped Classical

variable {α : Type*} {V : Type*} [LinearOrder α] [LinearOrder V] [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {U R : Finset G.edgeSet}
  {f : V ↪ α} {b c : Board α}

def target (s : Step G U) : Option (Finset G.edgeSet) :=
  match s with
  | .peel t _ _ _ => some t
  | _ => none

structure Shorter (b c : Board α) (f : V ↪ α) (G : SimpleGraph V) (U : Finset G.edgeSet) : Prop where
  back : b.Extends c
  down : ∃ R ⊂ U, c.Represents f G R

namespace Represents

variable (h : b.Represents f G U)
include h

lemma smaller (s : Step G U) (eq : target s = some R)
    (v : c.live = b.live) (g : c.edge = b.edge) (sub : c.sites ⊆ b.sites)
    (a : ∀ e : G.edgeSet, code f e ∈ c.sites ↔ e ∈ R) :
    Shorter b c f G U := by
  have rep : c.Represents f G R := by
    refine ⟨fun _ => v.symm ▸ h.live _,?_,?_,?_⟩
    · rw [v,g]
      exact h.ends
    · rw [g]
      exact h.edge
    ext z
    rw [mem_image]
    constructor
    · intro hz
      have m := sub hz
      rw [h.sites] at m
      obtain ⟨e,_,rfl⟩ := mem_image.mp m
      exact ⟨e,(a e).mp hz,rfl⟩
    rintro ⟨e,he,rfl⟩
    exact (a e).mpr he
  cases s with
  | peel t lt small extend =>
    have et : t = R := Option.some.inj eq
    subst t
    refine ⟨⟨?_,?_⟩,R,lt,rep⟩
    · have incl : b.sites \ c.sites ⊆ (U \ R).image (code f) := by
        intro z hz
        obtain ⟨hu,hn⟩ := mem_sdiff.mp hz
        rw [h.sites] at hu
        obtain ⟨e,he,rfl⟩ := mem_image.mp hu
        exact mem_image_of_mem _ (mem_sdiff.mpr ⟨he,mt (a e).mpr hn⟩)
      exact (card_le_card incl).trans (card_image_le.trans small)
    intro z hz
    obtain ⟨d,hd,keep⟩ := extend _ (rep.pulls hz)
    obtain ⟨w,hw,ew⟩ := h.pushes hd
    refine ⟨w,hw,?_⟩
    intro e he hc
    rw [h.sites] at he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact (ew x).trans (keep x ((a x).mp hc))
  | _ => simp [target] at eq

lemma peel {q : Fin 2 → α} (t : b.low q) : Shorter b (b.peel q) f G U := by
  obtain ⟨x,y,l,r,g,he⟩ := h.pair t.1
  have eq : code f (site g) = name (q 0) (q 1) := by rw [code_site,l,r]
  have hl : Low U (site g) := ⟨he,by rw [← h.count he,eq]; exact t.2⟩
  apply h.smaller (c := b.peel q) (R := U.erase (site g)) (lowStep hl) rfl rfl rfl (erase_subset _ _)
  intro e
  simp only [Board.peel,mem_erase,← eq,h.active,ne_eq,(code_inj f G).eq_iff]

lemma triangle {q : Fin 3 → α} (hd : ∀ x, G.degree x ≤ 4) (t : b.triangle q) :
    Shorter b (b.triPeel q) f G U := by
  obtain ⟨x,y,l,r,g,he⟩ := h.pair t.1
  obtain ⟨z,k⟩ := (h.live _).mp (h.ends _ _ t.2.1).2
  have j : G.Adj x z := (h.edge _ _).mp (by rw [l,k]; exact t.2.1)
  have a : G.Adj y z := (h.edge _ _).mp (by rw [r,k]; exact t.2.2)
  have ht : Triangle U ![x,y,z] := ⟨g,j,a,site g,he,rfl⟩
  apply h.smaller (c := b.triPeel q) (R := U \ {site g,site j,site a}) (triangleStep hd ht)
    rfl rfl rfl sdiff_subset
  intro e
  have p : code f (site g) = name (q 0) (q 1) := by rw [code_site,l,r]
  have s : code f (site j) = name (q 0) (q 2) := by rw [code_site,l,k]
  have u : code f (site a) = name (q 1) (q 2) := by rw [code_site,r,k]
  simp only [triPeel,mem_sdiff,mem_insert,mem_singleton,← p,← s,← u,h.active,
    (code_inj f G).eq_iff]

omit [LinearOrder V] [Fintype V] [DecidableRel G.Adj] in
lemma patchTest (p : Fin 8 → V) : b.patch (f ∘ p) ↔ PatchTest U p := by
  unfold Board.patch PatchTest
  simp only [Function.comp_apply,h.mem,implies_true,true_and,f.injective.eq_iff,h.edge,h.has]
  constructor
  · rintro ⟨i,g,a,j,e,he,eq⟩
    exact ⟨⟨fun _ _ => i _ _,g,a⟩,e,he,j,eq⟩
  rintro ⟨t,e,he,j,eq⟩
  exact ⟨fun _ _ heq => t.inj heq,t.edges,t.exactOnSix,j,e,he,eq⟩

lemma patch {q : Fin 8 → α} (hd : ∀ x, G.degree x ≤ 4) (t : b.patch q) :
    Shorter b (b.patchPeel q) f G U := by
  choose p hp using fun i => (h.live _).mp (t.1 i)
  have eq : f ∘ p = q := funext hp
  subst q
  have ht := (h.patchTest p).mp t
  apply h.smaller (c := b.patchPeel (f ∘ p)) (R := U \ ht.1.sites) (patchStep hd ht)
    rfl rfl rfl (filter_subset _ _)
  intro e
  rw [Board.patchPeel,mem_filter,h.active,mem_sdiff]
  have x (i : Fin 10) : name (f (p (Patch.row i))) (f (p (Patch.col i))) =
      code f (ht.1.e i) := rfl
  simp only [Function.comp_apply,x,(code_inj f G).eq_iff,Patch.Frame.sites,mem_image,
    mem_univ,true_and,eq_comm]

end Represents
end ErdosNesetrilDelta4.RAM.Board
