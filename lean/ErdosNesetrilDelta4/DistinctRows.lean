module

public import ErdosNesetrilDelta4.SameRow

@[expose] public section

namespace ErdosNesetrilDelta4.RedStar

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : RedStar G} {i j k l m n x y z u w : V}

lemma Arrow.hits (t : p.Arrow k m u) (ht : ¬TriangularVertex G p.root)
    (a : p.Leg i x) (b : p.Leg j y) (ha : p.Single i x) (hb : p.Single j y)
    (hij : i ≠ j) : G.Adj i u ∨ G.Adj j u := by
  by_contra! hn
  exact t.clean ⟨x,y,(a.missing t.toLeg ha ht hn.1).symm,(b.missing t.toLeg hb ht hn.2).symm,
    a.two_singles b ha hb hij (no_triangle_edge ht (p.row.mp a.row) (p.row.mp b.row))⟩

lemma Arrow.no_miss (t : p.Arrow k m u) (ht : ¬TriangularVertex G p.root)
    (a : p.Leg i x) (b : p.Leg j y) (ha : p.Single i x) (hb : p.Single j y)
    (hij : i ≠ j) (hx : TriangularVertex G x) : G.Adj i u := by
  by_contra hn
  have hj := (t.hits ht a b ha hb hij).resolve_left hn
  have hxu := a.missing t.toLeg ha ht hn
  have hxy := a.two_singles b ha hb hij (no_triangle_edge ht (p.row.mp a.row) (p.row.mp b.row))
  have hyu : y ≠ u := by
    intro e
    have h₁ := hb _ t.src (e.symm ▸ t.link)
    have h₂ := hb _ t.row (e.symm ▸ t.adj)
    exact t.diff (h₁.trans h₂.symm)
  exact p.active.squares_avoid p.four
    (show Square G x y j u from ⟨hxy,b.adj.symm,hj,hxu.symm,(b.disjoint_rows a).symm,hyu⟩) hx

lemma triangle_no_arrow (ht : ¬TriangularVertex G p.root) (a : p.Leg i x) (b : p.Leg j y)
    (c : p.Leg l z) (ha : p.Single i x) (hb : p.Single j y) (hc : p.Single l z)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (t : p.Arrow k m u) : False := by
  have hxy := a.two_singles b ha hb hij (no_triangle_edge ht (p.row.mp a.row) (p.row.mp b.row))
  have hxz := a.two_singles c ha hc hil (no_triangle_edge ht (p.row.mp a.row) (p.row.mp c.row))
  have hyz := b.two_singles c hb hc hjl (no_triangle_edge ht (p.row.mp b.row) (p.row.mp c.row))
  have h₁ := t.no_miss ht a b ha hb hij ⟨y,z,hxy,hxz,hyz⟩
  have h₂ := t.no_miss ht b a hb ha hij.symm ⟨x,z,hxy.symm,hyz,hxz⟩
  have h₃ := t.no_miss ht c a hc ha hil.symm ⟨x,y,hxz.symm,hyz.symm,hxy⟩
  exact Patch.no_third p.hubs t.away.symm hij hil hjl (p.row.mp a.row) (p.row.mp b.row)
    (p.row.mp c.row) h₁.symm h₂.symm h₃.symm

lemma both_same_target (a : p.Leg i x) (b : p.Leg j y) (ht : ¬TriangularVertex G p.root)
    (hb : p.Single j y) (hij : i ≠ j) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (t : p.Arrow k i u) (s : p.Arrow l i w) : False := by
  have hyu := b.missing t.toLeg hb ht (fun h => (t.only b.row h).elim hij.symm hjk)
  have hyw := b.missing s.toLeg hb ht (fun h => (s.only b.row h).elim hij.symm hjl)
  have huw : u ≠ w := fun e => (s.only t.src (e ▸ t.link)).elim t.diff hkl
  have hvu : SquareLink G i p.root u :=
    ⟨t.away.symm,(p.row.mp a.row).symm,t.adj,k,t.diff,p.row.mp t.src,t.link.symm⟩
  have hvw : SquareLink G i p.root w :=
    ⟨s.away.symm,(p.row.mp a.row).symm,s.adj,l,s.diff,p.row.mp s.src,s.link.symm⟩
  exact p.patch _ _ _ _ hvu hvw
    ⟨huw,t.adj,s.adj,y,(a.disjoint_rows b).symm,hyu.symm,hyw.symm⟩

lemma different_targets (a : p.Leg i x) (b : p.Leg j y) (ht : ¬TriangularVertex G p.root)
    (ha : p.Single i x) (hb : p.Single j y) (hij : i ≠ j) (hil : i ≠ l) (hjk : j ≠ k)
    (t : p.Arrow k i u) (s : p.Arrow l j w) : False := by
  have hju : ¬G.Adj j u := fun h => (t.only b.row h).elim hij.symm hjk
  have hiw : ¬G.Adj i w := fun h => (s.only a.row h).elim hij hil
  have hyu := b.missing t.toLeg hb ht hju
  have hxw := a.missing s.toLeg ha ht hiw
  have hr := no_triangle_edge ht (p.row.mp a.row) (p.row.mp b.row)
  have hxy := a.two_singles b ha hb hij hr
  have huw := t.toLeg.force s.toLeg hij hr hiw hju
  have hux : u ≠ x := fun e => t.diff (ha _ t.src (e ▸ t.link))
  have hwy : w ≠ y := fun e => s.diff (hb _ s.src (e ▸ s.link))
  exact Patch.no_third p.hubs hux (a.disjoint_rows s.toLeg) (a.disjoint_rows b) hwy
    t.adj.symm huw hyu.symm a.adj.symm hxw hxy

lemma two_omit (ht : ¬TriangularVertex G p.root) (a : p.Leg i x) (b : p.Leg j y)
    (ha : p.Single i x) (hb : p.Single j y) (hij : i ≠ j) (hk : k ∈ p.senders)
    (hl : l ∈ p.senders) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) : False := by
  obtain ⟨m,u,t⟩ := (mem_filter.mp hk).2
  obtain ⟨n,w,s⟩ := (mem_filter.mp hl).2
  have hm : i = m ∨ j = m := by
    rcases t.hits ht a b ha hb hij with hu|hu
    · exact .inl ((t.only a.row hu).resolve_right hik)
    · exact .inr ((t.only b.row hu).resolve_right hjk)
  have hn : i = n ∨ j = n := by
    rcases s.hits ht a b ha hb hij with hw|hw
    · exact .inl ((s.only a.row hw).resolve_right hil)
    · exact .inr ((s.only b.row hw).resolve_right hjl)
  rcases hm with hm|hm <;> rcases hn with hn|hn <;> subst m <;> subst n
  · exact both_same_target a b ht hb hij hjk hjl hkl t s
  · exact different_targets a b ht ha hb hij hil hjk t s
  · exact different_targets b a ht hb ha hij.symm hjl hik t s
  · exact both_same_target b a ht ha hij.symm hik hil hkl t s

theorem nearby (p : RedStar G) : p.near.card ≤ 5 := by
  by_cases ht : TriangularVertex G p.root
  · exact p.triangular_root ht
  by_contra! hn
  have hcap := p.send_cap
  have hch := p.near_charge
  have unique {r t a' b' : V} (a : p.Leg r a') (b : p.Leg t b') (ha : p.Single r a')
      (hb : p.Single t b') (h : site a.adj ≠ site b.adj) : r ≠ t := by
    rintro rfl
    exact hn.not_ge (same_row ht a b ha hb (fun eq => h (site_eq_iff.mpr (.inl ⟨rfl,eq⟩))))
  have hsmall : p.singles.card ≤ 4 := by
    rw [← p.rows_card]
    apply cover_count (fun e r => ∃ x, ∃ a : p.Leg r x, p.Single r x ∧ e = site a.adj)
    · intro e he
      obtain ⟨i,x,a,ha,rfl⟩ := p.receive he
      exact ⟨i,a.row,x,a,ha,rfl⟩
    · rintro _ _ _ _ r _ ⟨x,a,ha,rfl⟩ ⟨y,b,hb,rfl⟩
      exact Classical.byContradiction fun h => unique a b ha hb h rfl
  obtain ⟨e,he,f,hf,hne⟩ := one_lt_card.mp (show 1 < p.singles.card by omega)
  obtain ⟨i,x,a,ha,rfl⟩ := p.receive he
  obtain ⟨j,y,b,hb,rfl⟩ := p.receive hf
  have hij := unique a b ha hb hne
  by_cases h3 : 3 ≤ p.singles.card
  · have hlt : ({site a.adj,site b.adj} : Finset G.edgeSet).card < p.singles.card := by
      rw [card_pair hne]
      omega
    obtain ⟨g,hg,hg'⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨l,z,c,hc,rfl⟩ := p.receive hg
    have hil := unique a c ha hc (fun eq => hg' (mem_insert.mpr (.inl eq.symm)))
    have hjl := unique b c hb hc (fun eq => hg' (mem_insert.mpr (.inr (mem_singleton.mpr eq.symm))))
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < p.senders.card by omega)
    obtain ⟨m,u,t⟩ := (mem_filter.mp hk).2
    exact triangle_no_arrow ht a b c ha hb hc hij hil hjl t
  have heq : p.senders = p.rows :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [p.rows_card]; omega)
  have hpair : ({i,j} : Finset V) ⊆ p.rows := insert_subset a.row (singleton_subset_iff.mpr b.row)
  have hl : 1 < (p.rows \ {i,j}).card := by
    rw [card_sdiff_of_subset hpair,p.rows_card,card_pair hij]
    decide
  obtain ⟨k,hk,l,hl,hkl⟩ := one_lt_card.mp hl
  obtain ⟨hk,hnk⟩ := mem_sdiff.mp hk
  obtain ⟨hl,hnl⟩ := mem_sdiff.mp hl
  simp only [mem_insert,mem_singleton,not_or] at hnk hnl
  rw [← heq] at hk hl
  exact two_omit ht a b ha hb hij hk hl (Ne.symm hnk.1) (Ne.symm hnl.1) (Ne.symm hnk.2) (Ne.symm hnl.2) hkl

end ErdosNesetrilDelta4.RedStar
