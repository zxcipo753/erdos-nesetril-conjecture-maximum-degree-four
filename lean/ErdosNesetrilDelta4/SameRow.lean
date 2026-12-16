module

public import ErdosNesetrilDelta4.Arrows

@[expose] public section

namespace ErdosNesetrilDelta4.RedStar

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : RedStar G} {i j k x y z w : V}

include p in
lemma fifth {t u v a b c : V} (htu : t ≠ u) (htv : t ≠ v) (htb : t ≠ b)
    (huv : u ≠ v) (hub : u ≠ b) (hvb : v ≠ b)
    (hat : G.Adj a t) (hau : G.Adj a u) (hav : G.Adj a v) (hab : G.Adj a b)
    (hac : G.Adj a c) : c = t ∨ c = u ∨ c = v ∨ c = b := by
  have he : G.neighborFinset a = {t,u,v,b} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hat,hau,hav,hab]
    · rw [card_neighborFinset_eq_degree,p.reg,
        card_insert_of_notMem (by simp [htu,htv,htb]),card_triple_eq_three_iff.mpr ⟨huv,hub,hvb⟩]
  have hm := (G.mem_neighborFinset _ _).mpr hac
  simpa only [he,mem_insert,mem_singleton] using hm

lemma same_row (ht : ¬TriangularVertex G p.root) (a : p.Leg i x) (b : p.Leg i y)
    (ha : p.Single i x) (hb : p.Single i y) (hxy : x ≠ y) : p.near.card ≤ 5 := by
  let A := incident p.near i
  let B := (p.near \ A).filter fun e => ∃ z ∈ e.val, z ∉ p.rows ∧ G.Adj i z
  let C := (p.near \ A) \ B
  have dec : p.near.card ≤ A.card + B.card + C.card := by
    have := card_le_card_sdiff_add_card (s := p.near) (t := A)
    have := card_le_card_sdiff_add_card (s := p.near \ A) (t := B)
    unfold C
    omega
  have low : A.card ≤ 3 := p.leg_card i a.row
  have off {j z : V} (d : p.Leg j z) (h : site d.adj ∈ p.near \ A) : j ≠ i :=
    fun eq => (mem_sdiff.mp h).2 (mem_incident.mpr
      ⟨(mem_sdiff.mp h).1,site_mem.mpr (.inl eq.symm)⟩)
  have bore {e : G.edgeSet} (he : e ∈ B) :
      ∃ j z, ∃ d : p.Arrow i j z, e = site d.adj ∧ z ≠ x ∧ z ≠ y := by
    obtain ⟨he,z,hz,hn,hiz⟩ := mem_filter.mp he
    obtain ⟨j,w,d,rfl⟩ := p.leg_of_near (mem_sdiff.mp he).1
    have hji := off d he
    have hw := (site_mem.mp hz).resolve_left (fun h => hn (h.symm ▸ d.row))
    subst w
    exact ⟨j,z,⟨d,a.row,hji.symm,hiz⟩,rfl,fun eq => hji (ha _ d.row (eq ▸ d.adj)),
      fun eq => hji (hb _ d.row (eq ▸ d.adj))⟩
  have one : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨j,z,d,rfl,_⟩ := bore he
    obtain ⟨k,w,g,rfl,_⟩ := bore hf
    exact site_eq_iff.mpr (.inl (d.unique g))
  have details {e : G.edgeSet} (he : e ∈ C) :
      ∃ j z, ∃ d : p.Leg j z, e = site d.adj ∧ ¬G.Adj i z ∧ G.Adj x z ∧ G.Adj y z := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨j,z,d,rfl⟩ := p.leg_of_near (mem_sdiff.mp he).1
    have hiz : ¬G.Adj i z := fun h => hn (mem_filter.mpr
      ⟨he,z,Sym2.mem_mk_right _ _,d.outside,h⟩)
    exact ⟨j,z,d,rfl,hiz,a.missing d ha ht hiz,b.missing d hb ht hiz⟩
  by_cases hC : C.card ≤ 1
  · omega
  obtain ⟨e,he,f,hf,hne⟩ := one_lt_card.mp (lt_of_not_ge hC)
  obtain ⟨j,z,d,rfl,hiz,hxz,hyz⟩ := details he
  have unique {w : V} (hw : w ∉ p.rows) (hu : G.Adj x w) (hv : G.Adj y w) : w = z :=
    (p.two_common hxy a.adj.symm hxz b.adj.symm hyz
      (a.disjoint_rows d) hu hv).resolve_left (fun eq => hw (eq.symm ▸ a.row))
  have two : C.card ≤ 2 := by
    refine (card_le_card (t := incident p.near z) ?_).trans (p.col_bound z d.away d.outside)
    intro g hg
    have hnear := (mem_sdiff.mp (mem_sdiff.mp hg).1).1
    obtain ⟨k,w,g',rfl,_,hu,hv⟩ := details hg
    exact mem_incident.mpr ⟨hnear,site_mem.mpr (.inr (unique g'.outside hu hv).symm)⟩
  obtain ⟨k,w,g,rfl,_,hu,hv⟩ := details hf
  have hwe := unique g.outside hu hv
  subst w
  have hjk : j ≠ k := fun eq => hne (site_eq_iff.mpr (.inl ⟨eq,rfl⟩))
  have blocked {u : V} (c : p.Leg i u) (hux : u ≠ x) (huy : u ≠ y) : False := by
    have hzu : G.Adj z u := by
      have hij : i ≠ j := fun eq => hiz (eq.symm ▸ d.adj)
      have hik : i ≠ k := fun eq => hiz (eq.symm ▸ g.adj)
      by_cases hju : G.Adj j u
      · have hku := Patch.no_third p.hubs c.away.symm hij hik hjk (p.row.mp a.row)
          (p.row.mp d.row) (p.row.mp g.row) c.adj.symm hju.symm
        exact g.force c hik.symm (no_triangle_edge ht (p.row.mp g.row) (p.row.mp a.row))
          (fun h => hku h.symm) hiz
      · exact d.force c hij.symm (no_triangle_edge ht (p.row.mp d.row) (p.row.mp a.row))
          hju hiz
    have hit := p.fifth hjk (d.disjoint_rows a) (d.disjoint_rows b) (g.disjoint_rows a)
      (g.disjoint_rows b) hxy d.adj.symm g.adj.symm hxz.symm hyz.symm hzu
    exact hit.elim (d.disjoint_rows c).symm (fun h =>
      h.elim (g.disjoint_rows c).symm (fun h' => h'.elim hux huy))
  have hA : A ⊆ {site a.adj,site b.adj} := by
    intro e he
    obtain ⟨hnear,hie⟩ := mem_incident.mp he
    obtain ⟨l,u,c,rfl⟩ := p.leg_of_near hnear
    have hil := (site_mem.mp hie).resolve_right (a.disjoint_rows c)
    subst l
    rw [mem_insert,mem_singleton]
    by_cases hux : u = x
    · exact .inl (site_eq_iff.mpr (.inl ⟨rfl,hux⟩))
    by_cases huy : u = y
    · exact .inr (site_eq_iff.mpr (.inl ⟨rfl,huy⟩))
    exact (blocked c hux huy).elim
  have := card_le_card hA
  have := card_pair_eq_one_or_two (a := site a.adj) (b := site b.adj)
  omega

end ErdosNesetrilDelta4.RedStar
