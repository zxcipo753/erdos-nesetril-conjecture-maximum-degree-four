module

public import ErdosNesetrilDelta4.RedLeg

@[expose] public section

namespace ErdosNesetrilDelta4

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace RedStar

structure Across (p : RedStar G) (i j x y : V) : Prop where
  edge : Mark p.far x y
  left : G.Adj i x
  right : G.Adj j y

variable {p : RedStar G} {i j x y z w : V}

lemma Across.swap (a : p.Across i j x y) : p.Across j i y x := ⟨a.edge.rev,a.right,a.left⟩
lemma Across.adj (a : p.Across i j x y) : G.Adj x y := a.edge.adj
lemma Across.marked (a : p.Across i j x y) : Mark p.Q x y := p.far_mark a.edge
lemma Across.omit (a : p.Across i j x y) : ¬G.Adj i y :=
  fun h => p.clean a.marked a.left.symm h.symm
lemma Across.other (a : p.Across i j x y) (b : p.Across i j z w) : x ≠ w :=
  fun e => b.omit (e ▸ a.left)
lemma Across.free (a : p.Across i j x y) (hi : i ∈ p.I) : i ≠ y :=
  fun e => (p.ends_out a.edge.rev).2 (e ▸ (mem_filter.mp hi).1)

lemma Across.reach (a : p.Across i j x y) (b : p.Across i j z w)
    (hi : ¬TriangularVertex G i) (hj : ¬TriangularVertex G j) :
    G.Adj x w ∨ G.Adj z y := by
  have hxw := a.other b
  have hyz := a.swap.other b.swap
  have hxz := no_triangle_edge hi a.left b.left
  have hyw := no_triangle_edge hj a.right b.right
  have ha := Mark.reach p.clique a.marked b.marked
  have hadj := a.adj
  have hb := b.adj
  by_contra! hn
  have h' : ¬G.Adj y z := fun k => hn.2 k.symm
  grind

lemma Thin.far_pair (h : p.Thin) (hi : i ∈ p.I) (hj : j ∈ p.I) (hne : i ≠ j)
    {e : G.edgeSet} (he : e ∈ p.far) :
    ∃ x y, ∃ a : p.Across i j x y, e = site a.adj := by
  obtain ⟨x,y,hxy,rfl⟩ := site_cases e
  have ha : Mark p.far x y := ⟨hxy,he⟩
  have other {u v : V} (hm : Mark p.far u v) (hu : G.Adj i u) : G.Adj j v :=
    (p.cover hm hj).resolve_left fun hju =>
      hne (h.avoid hi (mem_filter.mp hj).1 (p.ends_out hm).1 hu hju).symm
  rcases p.cover ha hi with hx|hy
  · exact ⟨x,y,⟨ha,hx,other ha hx⟩,rfl⟩
  · exact ⟨y,x,⟨ha.rev,hy,other ha.rev hy⟩,(site_swap hxy).symm⟩

lemma Thin.far_eq (h : p.Thin) (hi : i ∈ p.I) (hj : j ∈ p.I)
    (a : p.Across i j x y) (b : p.Across i j z w) (hxw : G.Adj x w) :
    x = z ∧ y = w := by
  have h₁ : x = z := by
    by_contra hn
    exact h.no_square b.marked
      ⟨b.adj,hxw.symm,a.left.symm,b.left,Ne.symm hn,(b.free hi).symm⟩
  have h₂ : y = w := by
    by_contra hn
    exact h.no_square a.marked
      ⟨a.adj,a.right.symm,b.right,hxw.symm,(a.swap.free hj).symm,hn⟩
  exact ⟨h₁,h₂⟩

lemma Thin.far_bound (h : p.Thin) : p.I.card + p.far.card ≤ 4 := by
  rcases p.far.eq_empty_or_nonempty with he|⟨e,he⟩
  · simpa [he] using p.cap
  obtain ⟨i,hi,j,hj,hij⟩ := p.two_rows
  obtain ⟨x,y,a,rfl⟩ := h.far_pair hi hj hij he
  have hs : p.I ⊆ {i,j} := by
    intro k hk
    rw [mem_insert,mem_singleton]
    rcases p.cover a.edge hk with hkx|hky
    · exact .inl (h.avoid hi (mem_filter.mp hk).1 (p.ends_out a.edge).1 a.left hkx)
    · exact .inr (h.avoid hj (mem_filter.mp hk).1 (p.ends_out a.edge.rev).1 a.right hky)
  have hf : p.far ⊆ {site a.adj} := by
    intro f hf
    obtain ⟨z,w,b,rfl⟩ := h.far_pair hi hj hij hf
    apply mem_singleton.mpr
    rw [site_eq_iff]
    left
    rcases a.reach b (h.clean (p.in_I.mp hi).rev) (h.clean (p.in_I.mp hj).rev) with ha|hb
    · obtain ⟨hx,hy⟩ := h.far_eq hi hj a b ha
      exact ⟨hx.symm,hy.symm⟩
    · exact h.far_eq hi hj b a hb
  have h₁ := card_le_card hs
  have h₂ := card_le_card hf
  rw [card_pair hij] at h₁
  rw [card_singleton] at h₂
  omega

theorem Thin.bound (h : p.Thin) : p.Q.card ≤ 7 := by
  rw [p.count]
  have := h.near_bound
  have := h.far_bound
  omega

end RedStar

theorem full_sites_bound {U Q : Finset G.edgeSet} (hr : ∀ z, G.degree z = 4) (a : Active G U)
    (hn : NoHubs G) (hp : NoPatch G) (hs : Q ⊆ U)
    (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet))
    (hf : ∀ e ∈ Q, (contacts (conflictGraph G) U e).card = 24) : Q.card ≤ 7 := by
  by_contra! hh
  obtain ⟨p,rfl,rfl⟩ := red_maximum hr a hn hp hs hq hh
  exact hh.not_ge (RedStar.Thin.bound (p := p) hf)

omit [Fintype V] [DecidableRel G.Adj] in
lemma ambient_clique {U : Finset G.edgeSet} (Q : Finset (U : Set G.edgeSet))
    (h : ((conflictGraph G).induce (U : Set G.edgeSet)).IsClique (Q : Set (U : Set G.edgeSet))) :
    Q.image Subtype.val ⊆ U ∧ (conflictGraph G).IsClique (↑(Q.image Subtype.val) : Set G.edgeSet) := by
  constructor
  · intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact z.property
  · intro e he f hf hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    exact h hx hy (fun heq => hne (congrArg Subtype.val heq))

lemma induced_full_filter {U : Finset G.edgeSet} (Q : Finset (U : Set G.edgeSet))
    (hq : ((conflictGraph G).induce (U : Set G.edgeSet)).IsClique (Q : Set (U : Set G.edgeSet))) :
    let H := (conflictGraph G).induce (U : Set G.edgeSet)
    let R := (Q.filter fun e => H.degree e = 24).image Subtype.val
    R ⊆ U ∧ (conflictGraph G).IsClique (R : Set G.edgeSet) ∧
      ∀ e ∈ R, (contacts (conflictGraph G) U e).card = 24 := by
  let H := (conflictGraph G).induce (U : Set G.edgeSet)
  let F := Q.filter fun e => H.degree e = 24
  have h : H.IsClique (F : Set (U : Set G.edgeSet)) :=
    fun _ hx _ hy => hq (mem_filter.mp hx).1 (mem_filter.mp hy).1
  obtain ⟨h₁,h₂⟩ := ambient_clique F h
  refine ⟨h₁,h₂,?_⟩
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact (contacts_degree_induce (conflictGraph G) U x).symm.trans (mem_filter.mp hx).2

end ErdosNesetrilDelta4
