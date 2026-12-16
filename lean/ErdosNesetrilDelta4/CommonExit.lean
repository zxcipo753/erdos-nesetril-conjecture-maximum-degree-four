module

public import ErdosNesetrilDelta4.Crossing

@[expose] public section

namespace ErdosNesetrilDelta4.RedStar

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An edge going out from the column meeting both selected rows. -/
structure Exit (p : RedStar G) (i j u z : V) : Prop where
  first : i ∈ p.I
  second : j ∈ p.I
  ne : i ≠ j
  edge : Mark p.far u z
  left : G.Adj i u
  right : G.Adj j u

variable {p : RedStar G} {i j u z w x y v t : V} {S : Finset G.edgeSet}

lemma Exit.rev (d : p.Exit i j u z) : p.Exit j i u z :=
  ⟨d.second,d.first,d.ne.symm,d.edge,d.right,d.left⟩

lemma Exit.row_clean (d : p.Exit i j u z) : ¬TriangularVertex G i :=
  p.active.squares_avoid p.four (red_square d.first d.second d.ne d.edge d.left d.right).next

lemma Exit.adj (d : p.Exit i j u z) : G.Adj u z := d.edge.adj

lemma Exit.misses (d : p.Exit i j u z) : ¬G.Adj i z :=
  fun h => p.clean (p.far_mark d.edge) d.left.symm h.symm

lemma Exit.distinct (d : p.Exit i j u z) (a : p.Across i j x y) : u ≠ x :=
  fun e => a.swap.omit (e ▸ d.right)

lemma Exit.sees (d : p.Exit i j u z) (a : p.Across i j x y) : G.Adj z x ∨ G.Adj z y := by
  have h := Mark.reach p.clique (p.far_mark d.edge) a.marked
  have h₁ := d.distinct a
  have h₂ := d.rev.distinct a.swap
  have h₃ : z ≠ x := fun e => d.misses (e.symm ▸ a.left)
  have h₄ : z ≠ y := fun e => d.rev.misses (e.symm ▸ a.right)
  have h₅ := no_triangle_edge d.row_clean d.left a.left
  have h₆ := no_triangle_edge d.rev.row_clean d.right a.right
  grind

lemma Exit.same_side (d : p.Exit i j u z) (a : p.Across i j x y) (b : p.Across i j v t)
    (hx : G.Adj z x) (hv : G.Adj z v) : x = v :=
  (p.two_common (far_free d.edge.rev d.first).symm d.left b.left d.adj.symm hv
    (d.distinct b) a.left hx).resolve_left (d.distinct a).symm

lemma Exit.independent (d : p.Exit i j u z) (a : p.Across i j x y) (hx : G.Adj z x)
    {v : V} (hv : G.Adj z v) : ¬G.Adj x v :=
  no_triangle_edge (p.active.squares_avoid p.four (show Square G z x i u from
    ⟨hx,a.left.symm,d.left,d.adj,far_free d.edge.rev d.first,(d.distinct a).symm⟩)) hx hv

lemma Exit.separate (d : p.Exit i j u z) (d' : p.Exit i j u w) (hn : z ≠ w)
    (a : p.Across i j x y) (hx : G.Adj z x) : ¬G.Adj w x :=
  fun hw => Patch.no_third p.hubs (d.distinct a) (far_free d.edge.rev d.first).symm
    (far_free d'.edge.rev d.first).symm hn d.left.symm d.adj d'.adj a.left.symm hx.symm hw.symm

lemma Exit.repeated (d : p.Exit i j u z) (h : p.Crosses i j S)
    (a : p.Across i j x y) (b : p.Across i j x w) (hx : G.Adj z x) (hn : y ≠ w) :
    S.card ≤ 2 := by
  have hs : S ⊆ {site a.adj,site b.adj} := by
    intro e he
    obtain ⟨v,t,c,rfl⟩ := h e he
    have hv : v = x := by
      by_contra hv
      have hzt := (d.sees c).resolve_left fun hz => hv (d.same_side c a hz hx)
      have hxt := d.independent a hx hzt
      exact a.no_chord b d.second hn hv
        ((a.reach c d.row_clean d.rev.row_clean).resolve_left hxt)
        ((b.reach c d.row_clean d.rev.row_clean).resolve_left hxt) (far_free c.edge d.second)
    subst v
    rw [mem_insert,mem_singleton]
    rcases a.through d.second b hn c with ht|ht
    · exact .inl (site_eq_iff.mpr (.inl ⟨rfl,ht⟩))
    · exact .inr (site_eq_iff.mpr (.inl ⟨rfl,ht⟩))
  have := card_pair_eq_one_or_two (a := site a.adj) (b := site b.adj)
  have := card_le_card hs
  omega

lemma Exit.consequence (d : p.Exit i j u z) (h : p.Crosses i j S)
    (a : p.Across i j x y) (b : p.Across i j v t) (hx : G.Adj z x) (hv : G.Adj z v)
    (hn : site a.adj ≠ site b.adj) : S.card ≤ 2 := by
  have heq := d.same_side a b hx hv
  subst v
  exact d.repeated h a b hx (fun he => hn (site_eq_iff.mpr (.inl ⟨rfl,he⟩)))

lemma Exit.two (d : p.Exit i j u z) (h : p.Crosses i j S) : S.card ≤ 2 := by
  by_contra! hn
  let R := fun (e : G.edgeSet) (r : Bool) =>
    ∃ x y, ∃ a : p.Across i j x y, e = site a.adj ∧
      if r then G.Adj z x else G.Adj z y
  have hc : S.card ≤ (univ : Finset Bool).card := by
    apply cover_count R
    · intro e he
      obtain ⟨x,y,a,rfl⟩ := h e he
      rcases d.sees a with hx|hy
      · exact ⟨true,mem_univ _,x,y,a,rfl,hx⟩
      · exact ⟨false,mem_univ _,x,y,a,rfl,hy⟩
    · rintro _ _ _ _ r _ ⟨x,y,a,rfl,ha⟩ ⟨v,t,b,rfl,hb⟩
      by_contra hne
      cases r
      · have hne' : site a.swap.adj ≠ site b.swap.adj := by
          intro he
          exact hne ((site_swap a.adj).symm.trans (he.trans (site_swap b.adj)))
        exact hn.not_ge (d.rev.consequence h.swap a.swap b.swap ha hb hne')
      · exact hn.not_ge (d.consequence h a b ha hb hne)
  simp at hc
  omega

lemma Exit.opposed (d : p.Exit i j u z) (d' : p.Exit i j u w) (hn : z ≠ w)
    (a : p.Across i j x y) (b : p.Across i j v t) (hx : G.Adj z x) (hv : G.Adj w v) :
    False := by
  have hwy := (d'.sees a).resolve_left (d.separate d' hn a hx)
  have hzt := (d.sees b).resolve_left (d'.separate d hn.symm b hv)
  exact (a.reach b d.row_clean d.rev.row_clean).elim (d.independent a hx hzt)
    (d'.independent b hv hwy)

lemma Exit.one (d : p.Exit i j u z) (d' : p.Exit i j u w) (hn : z ≠ w)
    (h : p.Crosses i j S) : S.card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨x,y,a,rfl⟩ := h e he
  obtain ⟨v,t,b,rfl⟩ := h f hf
  apply site_eq_iff.mpr
  left
  rcases d.sees a with hx|hy
  · have hwy := (d'.sees a).resolve_left (d.separate d' hn a hx)
    have hwt := (d'.sees b).resolve_left (d.opposed d' hn a b hx)
    have hv := (d.sees b).resolve_right (d'.rev.separate d.rev hn.symm b.swap hwt)
    exact ⟨d.same_side a b hx hv,d'.rev.same_side a.swap b.swap hwy hwt⟩
  · have hwx := (d'.sees a).resolve_right (d.rev.separate d'.rev hn a.swap hy)
    have hwv := (d'.sees b).resolve_right (d.rev.opposed d'.rev hn a.swap b.swap hy)
    have ht := (d.sees b).resolve_left (d'.separate d hn.symm b hwv)
    exact ⟨d'.same_side a b hwx hwv,d.rev.same_side a.swap b.swap hy ht⟩

lemma Exit.bound (d : p.Exit i j u z) : p.far.card ≤ 3 := by
  let A := incident p.far u
  let B := p.far \ A
  have h : p.Crosses i j B := by
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨x,y,h,rfl⟩ := site_cases e
    have hm : Mark p.far x y := ⟨h,he⟩
    have hneq : u ∉ (site h).val := fun hu => hn (mem_incident.mpr ⟨he,hu⟩)
    have go {x y : V} (a : Mark p.far x y) (hx : G.Adj i x) (hne : u ≠ x) : G.Adj j y :=
      (p.cover a d.second).resolve_left fun h' => hne
        (p.unique_col (mem_filter.mp d.first).1 (mem_filter.mp d.second).1 d.ne
          (p.ends_out d.edge).1 (p.ends_out a).1 d.left d.right hx h')
    rcases p.cover hm d.first with hx|hy
    · exact ⟨x,y,⟨hm,hx,go hm hx (fun h' => hneq (site_mem.mpr (.inl h')))⟩,rfl⟩
    · exact ⟨y,x,⟨hm.rev,hy,go hm.rev hy (fun h' => hneq (site_mem.mpr (.inr h')))⟩,(site_swap h).symm⟩
  have heq : B.card + A.card = p.far.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  by_cases low : A.card ≤ 1
  · have := d.two h
    omega
  have cap : A.card ≤ 2 := column_cap d.first d.second d.ne d.left d.right
  obtain ⟨e,he,hn⟩ := exists_mem_ne (lt_of_not_ge low) (site d.adj)
  obtain ⟨he,hu⟩ := mem_incident.mp he
  obtain ⟨w,hw,rfl⟩ := Hub.edge_at hu
  have d' : p.Exit i j u w := ⟨d.first,d.second,d.ne,⟨hw,he⟩,d.left,d.right⟩
  have := d.one d' (fun h' => hn (site_eq_iff.mpr (.inl ⟨rfl,h'.symm⟩))) h
  omega

theorem far_bound (p : RedStar G) : p.I.card + p.far.card ≤ 5 := by
  by_cases hm : 3 ≤ p.I.card
  · exact p.many_spokes hm
  obtain ⟨i,hi,j,hj,hij⟩ := p.two_rows
  by_cases he : ∃ u z, p.Exit i j u z
  · obtain ⟨_,_,d⟩ := he
    have := d.bound
    omega
  have hc : p.Crosses i j p.far := by
    intro e he'
    obtain ⟨x,y,h,rfl⟩ := site_cases e
    have a : Mark p.far x y := ⟨h,he'⟩
    have other {u v : V} (b : Mark p.far u v) (hu : G.Adj i u) : G.Adj j v :=
      (p.cover b hj).resolve_left fun h' => he ⟨u,v,hi,hj,hij,b,hu,h'⟩
    rcases p.cover a hi with hx|hy
    · exact ⟨x,y,⟨a,hx,other a hx⟩,rfl⟩
    · exact ⟨y,x,⟨a.rev,hy,other a.rev hy⟩,(site_swap h).symm⟩
  have := hc.bound hi hj hij
  omega

theorem clique_bound (p : RedStar G) : p.Q.card ≤ 10 := by
  rw [p.count]
  have := p.nearby
  have := p.far_bound
  omega

end ErdosNesetrilDelta4.RedStar
