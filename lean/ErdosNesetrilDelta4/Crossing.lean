module

public import ErdosNesetrilDelta4.FarRows

@[expose] public section

namespace ErdosNesetrilDelta4.RedStar

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : RedStar G} {i j x y z w u v : V} {S : Finset G.edgeSet}

/-- The two selected rows are met at opposite ends of every site of S. -/
def Crosses (p : RedStar G) (i j : V) (S : Finset G.edgeSet) : Prop :=
  ∀ e ∈ S, ∃ x y, ∃ a : p.Across i j x y, e = site a.adj

lemma Crosses.swap (h : p.Crosses i j S) : p.Crosses j i S := by
  intro e he
  obtain ⟨x,y,a,rfl⟩ := h e he
  exact ⟨y,x,a.swap,(site_swap a.adj).symm⟩

lemma Across.cross (a : p.Across i j x y) (b : p.Across i j z w)
    (h₁ : ¬ G.Adj x z) (h₂ : ¬ G.Adj y w) : G.Adj x w ∨ G.Adj z y := by
  have hxw := a.other b
  have hyz := a.swap.other b.swap
  have ha := Mark.reach p.clique a.marked b.marked
  have hadj := a.adj
  have hb := b.adj
  by_contra! hn
  have h' : ¬G.Adj y z := fun k => hn.2 k.symm
  grind

lemma Across.limited (a : p.Across i j x y) (b : p.Across i j x z) (hj : j ∈ p.I)
    (hyz : y ≠ z) (hw : G.Adj j w) (hxw : G.Adj x w) : w = y ∨ w = z :=
  p.two_common (far_free a.edge hj).symm a.right b.right a.adj b.adj hyz hw hxw

lemma Across.no_chord (a : p.Across i j x y) (b : p.Across i j x z)
    (hj : j ∈ p.I) (hyz : y ≠ z) (hu : u ≠ x) (huy : G.Adj u y) (huz : G.Adj u z)
    (huj : u ≠ j) : False :=
  Patch.no_third p.hubs hyz (far_free a.edge hj).symm huj.symm hu.symm
    a.right.symm a.adj.symm huy.symm b.right.symm b.adj.symm huz.symm

lemma Across.through (a : p.Across i j x y) (hj : j ∈ p.I) (b : p.Across i j x z)
    (hyz : y ≠ z) (c : p.Across i j x w) : w = y ∨ w = z :=
  a.limited b hj hyz c.right c.adj

lemma Crosses.left_small (h : p.Crosses i j S) (hi : i ∈ p.I)
    (h₁ : ∀ x y z, ∀ a : p.Across i j x y, ∀ b : p.Across i j x z,
      site a.adj ∈ S → site b.adj ∈ S → y = z) : S.card ≤ 3 := by
  have hsub : S.card ≤ ((G.neighborFinset i).erase p.root).card := by
    apply cover_count (fun e x => ∃ y, ∃ a : p.Across i j x y, e = site a.adj)
    · intro e he
      obtain ⟨x,y,a,rfl⟩ := h e he
      exact ⟨x,mem_erase.mpr ⟨(p.ends_out a.edge).1,(G.mem_neighborFinset _ _).mpr a.left⟩,y,a,rfl⟩
    · rintro _ he _ hf x _ ⟨y,a,rfl⟩ ⟨z,b,rfl⟩
      exact site_eq_iff.mpr (.inl ⟨rfl,h₁ x y z a b he hf⟩)
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (p.in_I.mp hi).adj.symm),
    card_neighborFinset_eq_degree,p.reg] at hsub
  exact hsub

def Linked (p : RedStar G) (i j : V) (S : Finset G.edgeSet) : Prop :=
  ∀ ⦃x y z w⦄, ∀ a : p.Across i j x y, ∀ b : p.Across i j z w,
    site a.adj ∈ S → site b.adj ∈ S → G.Adj x w ∨ G.Adj z y

lemma Crosses.linked_bound (h : p.Crosses i j S) (hi : i ∈ p.I) (hj : j ∈ p.I)
    (hl : p.Linked i j S) : S.card ≤ 3 := by
  by_cases h₁ : ∀ x y z, ∀ a : p.Across i j x y, ∀ b : p.Across i j x z,
      site a.adj ∈ S → site b.adj ∈ S → y = z
  · exact h.left_small hi h₁
  push Not at h₁
  obtain ⟨x,y,z,a,b,ha,hb,hyz⟩ := h₁
  let T := S \ {site a.adj, site b.adj}
  have remaining {e : G.edgeSet} (he : e ∈ T) :
      ∃ u w, ∃ c : p.Across i j u w, e = site c.adj ∧ u ≠ x ∧ (w = y ∨ w = z) := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨u,w,c,rfl⟩ := h e he
    have hux : u ≠ x := by
      rintro rfl
      apply hn
      rw [mem_insert,mem_singleton]
      rcases a.through hj b hyz c with heq|heq
      · exact .inl (site_eq_iff.mpr (.inl ⟨rfl,heq⟩))
      · exact .inr (site_eq_iff.mpr (.inl ⟨rfl,heq⟩))
    refine ⟨u,w,c,rfl,hux,?_⟩
    by_cases hxw : G.Adj x w
    · exact a.limited b hj hyz c.right hxw
    exact (a.no_chord b hj hyz hux ((hl a c ha he).resolve_left hxw)
      ((hl b c hb he).resolve_left hxw) (far_free c.edge hj)).elim
  have hsmall : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    have hes := (mem_sdiff.mp he).1
    have hfs := (mem_sdiff.mp hf).1
    obtain ⟨u,w,c,rfl,hu,hw⟩ := remaining he
    obtain ⟨v,t,d,rfl,hv,ht⟩ := remaining hf
    have hjoin := hl c d hes hfs
    have hwt : w = t := by
      by_contra hn
      rcases hjoin with hut|hvw
      · have hu' := c.adj
        exact a.no_chord b hj hyz hu (by grind) (by grind) (far_free c.edge hj)
      · have hv' := d.adj
        exact a.no_chord b hj hyz hv (by grind) (by grind) (far_free d.edge hj)
    subst t
    have hxw : G.Adj x w := by
      rcases hw with rfl|rfl
      · exact a.adj
      · exact b.adj
    have huv := p.two_common (c.free hi) a.left c.left hxw.symm c.adj.symm hu.symm d.left d.adj.symm
    exact site_eq_iff.mpr (.inl ⟨(huv.resolve_left hv).symm,rfl⟩)
  have hle := card_le_card_sdiff_add_card (s := S) (t := {site a.adj,site b.adj})
  have := card_pair_eq_one_or_two (a := site a.adj) (b := site b.adj)
  unfold T at hsmall
  omega

lemma Across.triangle_contact (a : p.Across i j x y) (b : p.Across i j z w)
    (hi : i ∈ p.I) (hj : j ∈ p.I) (ht : TriangularVertex G x)
    (hj' : ¬TriangularVertex G j) (hne : site a.adj ≠ site b.adj) : G.Adj x z := by
  have h₁ (h : G.Adj x w) : y = w := by
    by_contra hn
    exact p.active.squares_avoid p.four
      (show Square G x y j w from ⟨a.adj,a.right.symm,b.right,h.symm,far_free a.edge hj,hn⟩) ht
  have h₂ (h : G.Adj z y) : x = z := by
    by_contra hn
    exact p.active.squares_avoid p.four
      (show Square G x y z i from ⟨a.adj,h.symm,b.left.symm,a.left,hn,(a.free hi).symm⟩) ht
  by_contra hx
  rcases a.cross b hx (no_triangle_edge hj' a.right b.right) with h|h
  · have hw := h₁ h
    exact hne (site_eq_iff.mpr (.inl ⟨h₂ (hw.symm ▸ b.adj),hw⟩))
  · have hz := h₂ h
    exact hne (site_eq_iff.mpr (.inl ⟨hz,h₁ (hz.symm ▸ b.adj)⟩))

lemma Crosses.triangle_bound (h : p.Crosses i j S) (hi : i ∈ p.I) (hj : j ∈ p.I)
    (hj' : ¬TriangularVertex G j) (a : p.Across i j x y) (ht : TriangularVertex G x) :
    S.card ≤ 3 := by
  have hs : (S.erase (site a.adj)).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he',he⟩ := mem_erase.mp he
    obtain ⟨hf',hf⟩ := mem_erase.mp hf
    obtain ⟨z,w,b,rfl⟩ := h e he
    obtain ⟨u,v,c,rfl⟩ := h f hf
    have hxz := a.triangle_contact b hi hj ht hj' he'.symm
    have hxu := a.triangle_contact c hi hj ht hj' hf'.symm
    have hzu := (p.active.triangle_unique p.four a.left b.left hxz c.left a.left hxu.symm).resolve_left
      hxu.ne.symm
    subst u
    have hwt : w = v := by
      by_contra hn
      exact p.active.squares_avoid p.four (show Square G z w j v from
        ⟨b.adj,b.right.symm,c.right,c.adj.symm,far_free b.edge hj,hn⟩)
          ⟨i,x,b.left.symm,hxz.symm,a.left⟩
    exact site_eq_iff.mpr (.inl ⟨rfl,hwt⟩)
  have := pred_card_le_card_erase (a := site a.adj) (s := S)
  omega

lemma Crosses.row_bound (h : p.Crosses i j S) (hi : i ∈ p.I) (hj : j ∈ p.I)
    (hj' : ¬TriangularVertex G j) : S.card ≤ 3 := by
  by_cases ht : ∃ x y, p.Across i j x y ∧ TriangularVertex G x
  · obtain ⟨x,y,a,ht⟩ := ht
    exact h.triangle_bound hi hj hj' a ht
  apply h.linked_bound hi hj
  intro x y z w a b _ _
  apply a.cross b _ (no_triangle_edge hj' a.right b.right)
  exact fun h' => ht ⟨x,y,a,i,z,a.left.symm,h',b.left⟩

lemma Crosses.bound (h : p.Crosses i j S) (hi : i ∈ p.I) (hj : j ∈ p.I)
    (hij : i ≠ j) : S.card ≤ 3 := by
  by_cases hj' : TriangularVertex G j
  · apply h.swap.row_bound hj hi
    intro hi'
    obtain ⟨x,y,hjx,hjy,hxy⟩ := hj'
    have hsp := (p.in_I.mp hj).rev
    have he := p.active.beyond_triangle p.four hjx hjy hxy (p.sub hsp.mem)
      (p.in_I.mp hi).adj hij
    have := p.active.triangle_rank p.four hi'
    omega
  exact h.row_bound hi hj hj'

end ErdosNesetrilDelta4.RedStar
