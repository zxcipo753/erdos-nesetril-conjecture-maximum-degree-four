module

public import ErdosNesetrilDelta4.DistinctRows

@[expose] public section

namespace ErdosNesetrilDelta4.RedStar

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : RedStar G} {i j k l x y z w t : V}

lemma far_free (a : Mark p.far x y) (hi : i ∈ p.I) : x ≠ i :=
  fun he => (p.ends_out a).2 (he.symm ▸ (mem_filter.mp hi).1)

lemma red_square (hi : i ∈ p.I) (hk : k ∈ p.I) (hne : i ≠ k)
    (a : Mark p.far x y) (hix : G.Adj i x) (hkx : G.Adj k x) :
    Square G p.root i x k :=
  p.square_of_two (mem_filter.mp hi).1 (mem_filter.mp hk).1 hne (p.ends_out a).1 hix hkx

lemma column_cap (hi : i ∈ p.I) (hk : k ∈ p.I) (hne : i ≠ k)
    (hix : G.Adj i x) (hkx : G.Adj k x) : (incident p.far x).card ≤ 2 := by
  have hn : site hix ≠ site hkx :=
    fun h => (site_eq_iff.mp h).elim (fun he => hne he.1) (fun he => hix.ne he.1)
  exact incident_missing p.four (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) hn
    (fun h => far_free (show Mark p.far i x from ⟨hix,h⟩) hi rfl)
    (fun h => far_free (show Mark p.far k x from ⟨hkx,h⟩) hk rfl)

lemma move_col (a : p.Across i j x y) (b : p.Across i j z w)
    (hi : i ∈ p.I) (hj : j ∈ p.I) (hk : k ∈ p.I) (hik : i ≠ k) (hjk : j ≠ k)
    (hkx : G.Adj k x) (hxz : x ≠ z) : G.Adj z y := by
  have hkw : G.Adj k w := (p.cover b.edge hk).resolve_left fun hkz =>
    hxz (p.unique_col (mem_filter.mp hi).1 (mem_filter.mp hk).1 hik
      (p.ends_out a.edge).1 (p.ends_out b.edge).1 a.left hkx b.left hkz)
  have hs := red_square hi hk hik a.edge a.left hkx
  have ht := red_square hj hk hjk b.edge.rev b.right hkw
  have h₁ := p.active.squares_avoid p.four hs.next
  have h₂ := p.active.squares_avoid p.four ht.next
  have h₃ := p.active.squares_avoid p.four hs.reverse.next
  exact (a.reach b h₁ h₂).resolve_left (no_triangle_edge h₃ hkx hkw)

lemma repeated_col (a : p.Across i j x y) (b : p.Across i j x z)
    (hi : i ∈ p.I) (hj : j ∈ p.I) (hk : k ∈ p.I) (hik : i ≠ k) (hjk : j ≠ k)
    (hkx : G.Adj k x) (hyz : y ≠ z)
    (all : ∀ e ∈ p.far, ∃ u v, ∃ r : p.Across i j u v, e = site r.adj) :
    p.far.card ≤ 2 := by
  refine (card_le_card (t := incident p.far x) ?_).trans (column_cap hi hk hik a.left hkx)
  intro e he
  obtain ⟨u,v,r,rfl⟩ := all e he
  by_cases h : x = u
  · exact mem_incident.mpr ⟨he,site_mem.mpr (.inl h)⟩
  have huy := move_col a r hi hj hk hik hjk hkx h
  have huz := move_col b r hi hj hk hik hjk hkx h
  exact (Patch.no_third p.hubs hyz (far_free a.edge hj).symm (far_free r.edge hj).symm h
    a.right.symm a.adj.symm huy.symm b.right.symm b.adj.symm huz.symm).elim

structure Triple (p : RedStar G) (i j k : V) : Prop where
  first : i ∈ p.I
  second : j ∈ p.I
  third : k ∈ p.I
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  gap : ¬SquareLink G p.root i j

lemma triple (p : RedStar G) (h : 3 ≤ p.I.card) : ∃ i j k, p.Triple i j k := by
  obtain ⟨i,hi,j,hj,hij⟩ := p.two_rows
  have hlt : ({i,j} : Finset V).card < p.I.card := by rw [card_pair hij]; omega
  obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hn
  by_cases a : SquareLink G p.root i j
  · by_cases b : SquareLink G p.root i k
    · exact ⟨j,k,i,hj,hk,hi,Ne.symm hn.2,hij.symm,hn.1,p.patch _ _ _ _ a b⟩
    exact ⟨i,k,j,hi,hk,hj,Ne.symm hn.1,hij,hn.2,b⟩
  exact ⟨i,j,k,hi,hj,hk,hij,Ne.symm hn.1,Ne.symm hn.2,a⟩

lemma Triple.flip (r : p.Triple i j k) : p.Triple j i k := by
  refine ⟨r.second,r.first,r.third,r.ij.symm,r.jk,r.ik,?_⟩
  rintro ⟨hn,hj,hi,u,hu,hju,hiu⟩
  exact r.gap ⟨hn.symm,hi,hj,u,hu,hiu,hju⟩

lemma Triple.orient (r : p.Triple i j k) (e : G.edgeSet) (he : e ∈ p.far) :
    ∃ u v, ∃ a : p.Across i j u v, e = site a.adj := by
  obtain ⟨u,v,h,rfl⟩ := site_cases e
  have hm : Mark p.far u v := ⟨h,he⟩
  have other {a b : V} (m : Mark p.far a b) (hi : G.Adj i a) : G.Adj j b :=
    (p.cover m r.second).resolve_left fun hj =>
      r.gap ⟨r.ij,(p.in_I.mp r.first).adj,(p.in_I.mp r.second).adj,a,(p.ends_out m).1,hi,hj⟩
  rcases p.cover hm r.first with hu|hv
  · exact ⟨u,v,⟨hm,hu,other hm hu⟩,rfl⟩
  · exact ⟨v,u,⟨hm.rev,hv,other hm.rev hv⟩,(site_swap h).symm⟩

lemma Triple.same (r : p.Triple i j k) (a : p.Across i j x y) (b : p.Across i j z w)
    (hx : G.Adj k x) (hz : G.Adj k z) : x = z :=
  p.unique_col (mem_filter.mp r.first).1 (mem_filter.mp r.third).1 r.ik
    (p.ends_out a.edge).1 (p.ends_out b.edge).1 a.left hx b.left hz

lemma Triple.at_most_two (r : p.Triple i j k) : p.far.card ≤ 2 := by
  by_contra! hn
  let side := fun e : G.edgeSet => decide (∃ u ∈ e.val, G.Adj i u ∧ G.Adj k u)
  have hlt : (univ : Finset Bool).card < p.far.card := by simpa using hn
  obtain ⟨e,he,f,hf,hne,hs⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := side) (fun _ _ => mem_univ _)
  obtain ⟨x,y,a,rfl⟩ := r.orient e he
  obtain ⟨z,w,b,rfl⟩ := r.orient f hf
  have test {u v : V} (c : p.Across i j u v) : side (site c.adj) = true ↔ G.Adj k u := by
    unfold side
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨t,ht,hit,hkt⟩
      rcases site_mem.mp ht with rfl|rfl
      · exact hkt
      exact (c.omit hit).elim
    · exact fun h => ⟨u,Sym2.mem_mk_left _ _,c.left,h⟩
  have eq := (test a).symm.trans ((show side (site a.adj) = true ↔ side (site b.adj) = true
    by rw [hs]).trans (test b))
  by_cases hx : G.Adj k x
  · have heq := r.same a b hx (eq.mp hx)
    subst z
    have hyw : y ≠ w := fun h => hne (site_eq_iff.mpr (.inl ⟨rfl,h⟩))
    exact hn.not_ge (repeated_col a b r.first r.second r.third r.ik r.jk hx hyw r.orient)
  · have hy := (p.cover a.edge r.third).resolve_left hx
    have hw := (p.cover b.edge r.third).resolve_left (mt eq.mpr hx)
    have heq := r.flip.same a.swap b.swap hy hw
    subst w
    have hxz : x ≠ z := fun h => hne (site_eq_iff.mpr (.inl ⟨h,rfl⟩))
    exact hn.not_ge (repeated_col a.swap b.swap r.second r.first r.third r.jk r.ik hy hxz
      r.flip.orient)

lemma Triple.fourth (r : p.Triple i j k) (hl : l ∈ p.I) (hil : i ≠ l) (hkl : k ≠ l)
    (a : p.Across i j x y) (hx : G.Adj k x) : G.Adj l y :=
  (p.cover a.edge hl).resolve_left fun h =>
    Patch.no_third p.hubs (p.ends_out a.edge).1.symm r.ik hil hkl (p.in_I.mp r.first).adj
      (p.in_I.mp r.third).adj (p.in_I.mp hl).adj a.left.symm hx.symm h.symm

lemma Triple.rigid (r : p.Triple i j k) (hl : l ∈ p.I) (hil : i ≠ l) (hjl : j ≠ l)
    (hkl : k ≠ l) (a : p.Across i j x y) (b : p.Across i j z w) (hx : G.Adj k x) :
    x = z ∧ y = w := by
  have hy := r.fourth hl hil hkl a hx
  have hz : G.Adj k z := by
    by_contra hn
    have hw := (p.cover b.edge r.third).resolve_left hn
    have hz := r.flip.fourth hl hjl hkl b.swap hw
    have hzy := move_col a b r.first r.second r.third r.ik r.jk hx
      (fun he => hn (he ▸ hx))
    have hs := red_square r.second hl hjl a.edge.rev a.right hy
    exact p.active.squares_avoid p.four hs.reverse.next ⟨z,y,hz,hy,hzy⟩
  have hw := r.fourth hl hil hkl b hz
  exact ⟨r.same a b hx hz,p.unique_col (mem_filter.mp r.second).1 (mem_filter.mp hl).1 hjl
    (p.ends_out a.edge.rev).1 (p.ends_out b.edge.rev).1 a.right hy b.right hw⟩

theorem many_spokes (p : RedStar G) (h : 3 ≤ p.I.card) : p.I.card + p.far.card ≤ 5 := by
  obtain ⟨i,j,k,r⟩ := p.triple h
  by_cases h3 : p.I.card = 3
  · have := r.at_most_two
    omega
  have hlt : ({i,j,k} : Finset V).card < p.I.card := by
    rw [card_triple_eq_three_iff.mpr ⟨r.ij,r.ik,r.jk⟩]
    omega
  obtain ⟨l,hl,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hn
  have hle : p.far.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨x,y,a,rfl⟩ := r.orient e he
    obtain ⟨z,w,b,rfl⟩ := r.orient f hf
    apply site_eq_iff.mpr
    left
    rcases p.cover a.edge r.third with hx|hy
    · exact r.rigid hl (Ne.symm hn.1) (Ne.symm hn.2.1) (Ne.symm hn.2.2) a b hx
    · exact (r.flip.rigid hl (Ne.symm hn.2.1) (Ne.symm hn.1) (Ne.symm hn.2.2) a.swap b.swap hy).symm
  have := p.cap
  omega

end ErdosNesetrilDelta4.RedStar
