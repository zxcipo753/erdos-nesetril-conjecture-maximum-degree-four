module

public import ErdosNesetrilDelta4.FullClique

@[expose] public section

namespace ErdosNesetrilDelta4

open Finset SimpleGraph
open scoped Classical

theorem cover_count {α β : Type*} {S : Finset α} {T : Finset β} (R : α → β → Prop)
    (cover : ∀ x ∈ S, ∃ y ∈ T, R x y)
    (single : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ T, R x y → R z y → x = z) :
    S.card ≤ T.card := by
  choose f hf hg using (fun x : S => cover x.val x.property)
  rw [← card_attach]
  refine card_le_card_of_injOn f (fun x _ => hf x) ?_
  intro x _ z _ he
  apply Subtype.ext
  exact single _ x.property _ z.property _ (hf z) (he ▸ hg x) (hg z)

namespace RedStar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : RedStar G} {i j k l x y z : V}

/-- The second row of a double column sends the arrow. -/
structure Arrow (p : RedStar G) (j i x : V) : Prop extends p.Leg i x where
  src : j ∈ p.rows
  diff : j ≠ i
  link : G.Adj j x

lemma Arrow.sq (a : p.Arrow j i x) : Square G p.root i x j :=
  p.square_of_two a.row a.src a.diff.symm a.away a.adj a.link

lemma Arrow.clean (a : p.Arrow j i x) : ¬TriangularVertex G x :=
  p.active.squares_avoid p.four a.sq.next.next

lemma Arrow.only (a : p.Arrow j i x) (hk : k ∈ p.rows) (hx : G.Adj k x) : k = i ∨ k = j :=
  p.two_common a.away.symm (p.row.mp a.row) (p.row.mp a.src) a.adj.symm
    a.link.symm a.diff.symm (p.row.mp hk) hx.symm

lemma Arrow.unique (a : p.Arrow j i x) (b : p.Arrow j k y) : i = k ∧ x = y := by
  by_cases hi : i = k
  · subst k
    exact ⟨rfl,p.unique_col a.row a.src a.diff.symm a.away b.away a.adj a.link b.adj b.link⟩
  have nt := p.active.squares_avoid p.four a.sq
  have hxy := a.toLeg.force b.toLeg hi (no_triangle_edge nt (p.row.mp a.row) (p.row.mp b.row))
    (fun h => (b.only a.row h).elim hi a.diff.symm)
    (fun h => (a.only b.row h).elim (Ne.symm hi) b.diff.symm)
  exact (a.clean ⟨j,y,a.link.symm,hxy,b.link⟩).elim

lemma Leg.split (a : p.Leg i x) : p.Single i x ∨ ∃ j, p.Arrow j i x := by
  by_cases h : p.Single i x
  · exact .inl h
  unfold Single at h
  push Not at h
  obtain ⟨j,hj,hx,hn⟩ := h
  exact .inr ⟨j,a,hj,hn,hx⟩

def Sends (p : RedStar G) (e : G.edgeSet) (j : V) : Prop :=
  ∃ i x, ∃ a : p.Arrow j i x, e = site a.adj

noncomputable def senders (p : RedStar G) :=
  p.rows.filter fun j => ∃ i x, p.Arrow j i x

noncomputable def singles (p : RedStar G) :=
  p.near.filter fun e => ∃ i x, ∃ a : p.Leg i x, p.Single i x ∧ e = site a.adj

variable (p)

lemma near_charge : p.near.card ≤ p.singles.card + p.senders.card := by
  have h : (p.near \ p.singles).card ≤ p.senders.card := by
    apply cover_count p.Sends
    · intro e he
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      obtain ⟨i,x,a,rfl⟩ := p.leg_of_near he
      rcases a.split with hs|⟨j,hj⟩
      · exact (hn (mem_filter.mpr ⟨he,i,x,a,hs,rfl⟩)).elim
      exact ⟨j,mem_filter.mpr ⟨hj.src,i,x,hj⟩,i,x,hj,rfl⟩
    · rintro _ _ _ _ j _ ⟨i,x,a,rfl⟩ ⟨k,y,b,rfl⟩
      exact site_eq_iff.mpr (.inl (a.unique b))
  have hs : p.singles ⊆ p.near := filter_subset _ _
  have := card_sdiff_add_card_eq_card hs
  omega

lemma send_cap : p.senders.card ≤ 4 := (card_le_card (filter_subset _ _)).trans p.rows_card.le

lemma receive {e : G.edgeSet} (he : e ∈ p.singles) :
    ∃ i x, ∃ a : p.Leg i x, p.Single i x ∧ e = site a.adj := (mem_filter.mp he).2

lemma col_bound (x : V) (hx : x ≠ p.root) (hn : x ∉ p.rows) :
    (incident p.near x).card ≤ 2 := by
  have he : (incident p.near x).card ≤ (G.neighborFinset p.root ∩ G.neighborFinset x).card := by
    apply cover_count (fun e i => e.val = s(i,x))
    · intro e he
      obtain ⟨he,hm⟩ := mem_incident.mp he
      obtain ⟨i,y,a,rfl⟩ := p.leg_of_near he
      have hy := (site_mem.mp hm).resolve_left (fun h => hn (h.symm ▸ a.row))
      subst y
      exact ⟨i,mem_inter.mpr ⟨a.row,(G.mem_neighborFinset _ _).mpr a.adj.symm⟩,rfl⟩
    · intro e _ f _ i _ he hf
      exact Subtype.ext (he.trans hf.symm)
  exact he.trans (p.hubs _ _ hx.symm)

lemma triangular_root (ht : TriangularVertex G p.root) : p.near.card ≤ 5 := by
  have hs : p.I.card ≤ 2 := by
    rw [← p.red_card]
    exact (card_le_card (show incident p.Q p.root ⊆ incident p.U p.root from
      filter_subset_filter _ p.sub)).trans (p.active.triangle_rank p.four ht)
  have bound (i : V) : (incident p.near i).card ≤ 2 :=
    (card_le_card (show incident p.near i ⊆ incident p.Q i from
      filter_subset_filter _ p.near_sub)).trans ((p.maximal i).trans (p.red_card.le.trans hs))
  have single {r u : V} (a : p.Leg r u) : p.Single r u := by
    rcases a.split with h|⟨_,h⟩
    · exact h
    exact (p.active.squares_avoid p.four h.sq ht).elim
  by_cases h : ∃ i ∈ p.I, ∃ x, p.Leg i x
  · obtain ⟨i,hi,x,a⟩ := h
    have hsp := p.in_I.mp hi
    have h1 : (incident p.near i).card ≤ 1 := by
      have hn : site hsp.adj ∉ incident p.near i := by
        intro h'
        exact (mem_sdiff.mp (mem_inter.mp (mem_incident.mp h').1).1).2
          (mem_incident.mpr ⟨hsp.mem,Sym2.mem_mk_left _ _⟩)
      have hsub : insert (site hsp.adj) (incident p.near i) ⊆ incident p.Q i := by
        intro e he
        rcases mem_insert.mp he with rfl|he
        · exact mem_incident.mpr ⟨hsp.mem,Sym2.mem_mk_right _ _⟩
        exact mem_incident.mpr ⟨p.near_sub (mem_incident.mp he).1,(mem_incident.mp he).2⟩
      have hle := (card_le_card hsub).trans ((p.maximal i).trans (p.red_card.le.trans hs))
      rw [card_insert_of_notMem hn] at hle
      omega
    have hother : (p.near \ incident p.near i).card ≤ (G.neighborFinset x).card := by
      apply cover_count (fun e y => y ∈ e.val ∧ y ∉ p.rows)
      · intro e he
        obtain ⟨he,hn⟩ := mem_sdiff.mp he
        obtain ⟨j,y,b,rfl⟩ := p.leg_of_near he
        have hij : i ≠ j := fun eq => hn (mem_incident.mpr ⟨he,site_mem.mpr (.inl eq)⟩)
        have hxy := a.two_singles b (single a) (single b) hij (p.clean hsp (p.row.mp b.row))
        exact ⟨y,(G.mem_neighborFinset _ _).mpr hxy,Sym2.mem_mk_right _ _,b.outside⟩
      · intro e he f hf y _ hye hyf
        obtain ⟨j,z,b,rfl⟩ := p.leg_of_near (mem_sdiff.mp he).1
        obtain ⟨k,w,d,rfl⟩ := p.leg_of_near (mem_sdiff.mp hf).1
        have h₁ := (site_mem.mp hye.1).resolve_left (fun eq => hye.2 (eq.symm ▸ b.row))
        have h₂ := (site_mem.mp hyf.1).resolve_left (fun eq => hyf.2 (eq.symm ▸ d.row))
        subst z
        subst w
        exact site_eq_iff.mpr (.inl ⟨single d _ b.row b.adj,rfl⟩)
    rw [card_neighborFinset_eq_degree,p.reg] at hother
    have := card_le_card_sdiff_add_card (s := p.near) (t := incident p.near i)
    omega
  · have hc : p.near ⊆ (p.rows \ p.I).biUnion (incident p.near) := by
      intro e he
      obtain ⟨i,x,a,rfl⟩ := p.leg_of_near he
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨a.row,fun hi => h ⟨i,hi,x,a⟩⟩,
        mem_incident.mpr ⟨he,Sym2.mem_mk_left _ _⟩⟩
    have hle := (card_le_card hc).trans (card_biUnion_le_card_mul _ _ 2 (fun i _ => bound i))
    rw [card_sdiff_of_subset (show p.I ⊆ p.rows from filter_subset _ _),p.rows_card] at hle
    have := p.two
    omega

end RedStar
end ErdosNesetrilDelta4
