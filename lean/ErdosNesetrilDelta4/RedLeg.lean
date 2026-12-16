module

public import ErdosNesetrilDelta4.RedStar

@[expose] public section

namespace ErdosNesetrilDelta4.RedStar

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An oriented red incidence with the row first. -/
structure Leg (p : RedStar G) (i x : V) : Prop where
  row : i ∈ p.rows
  away : x ≠ p.root
  outside : x ∉ p.rows
  red : Mark p.Q i x

def Single (p : RedStar G) (i x : V) : Prop :=
  ∀ j ∈ p.rows, G.Adj j x → j = i

variable {p : RedStar G} {i j k x y z : V}

lemma Leg.adj (h : p.Leg i x) : G.Adj i x := h.red.adj
lemma Leg.site_mem (h : p.Leg i x) : site h.adj ∈ p.near := by
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨h.red.mem,?_⟩,Hub.site_touch.mpr (.inl h.row)⟩
  intro hm
  exact (ErdosNesetrilDelta4.site_mem.mp (mem_incident.mp hm).2).elim
    (p.row_ne h.row).symm h.away.symm

lemma Leg.disjoint_rows (a : p.Leg i x) (b : p.Leg j y) : i ≠ y :=
  fun e => b.outside (e ▸ a.row)

lemma Leg.force (a : p.Leg i x) (b : p.Leg j y) (hij : i ≠ j) (hr : ¬G.Adj i j)
    (hiy : ¬G.Adj i y) (hjx : ¬G.Adj j x) : G.Adj x y := by
  have h := Mark.reach p.clique a.red b.red
  have h₁ := a.disjoint_rows b
  have h₂ := b.disjoint_rows a
  have h₃ : x ≠ y := fun e => hiy (e ▸ a.adj)
  have h₄ : ¬G.Adj x j := fun h' => hjx h'.symm
  grind

lemma Leg.two_singles (a : p.Leg i x) (b : p.Leg j y) (ha : p.Single i x) (hb : p.Single j y)
    (hij : i ≠ j) (hr : ¬G.Adj i j) : G.Adj x y :=
  a.force b hij hr (fun h => hij (hb _ a.row h)) (fun h => hij (ha _ b.row h).symm)

lemma Leg.missing (a : p.Leg i x) (b : p.Leg j y) (ha : p.Single i x)
    (ht : ¬TriangularVertex G p.root) (hiy : ¬G.Adj i y) : G.Adj x y := by
  have hn : i ≠ j := fun e => hiy (e.symm ▸ b.adj)
  exact a.force b hn (no_triangle_edge ht (p.row.mp a.row) (p.row.mp b.row))
    hiy (fun h => hn (ha _ b.row h).symm)

variable (p)

lemma leg_of_near {e : G.edgeSet} (h : e ∈ p.near) :
    ∃ i x, ∃ a : p.Leg i x, e = site a.adj := by
  obtain ⟨i,hi,x,hx,hx',m,rfl⟩ := p.near_form h
  exact ⟨i,x,⟨hi,hx,hx',m⟩,rfl⟩

lemma leg_card (i : V) (hi : i ∈ p.rows) : (incident p.near i).card ≤ 3 := by
  let e := site (p.row.mp hi)
  have hn : e ∉ p.near := by
    intro h
    obtain ⟨hq,hv⟩ := mem_sdiff.mp (mem_inter.mp h).1
    exact hv (mem_incident.mpr ⟨hq,Sym2.mem_mk_left _ _⟩)
  have hsub : insert e (incident p.near i) ⊆ incident univ i := by
    intro f hf
    refine mem_incident.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hf with rfl|hf
    · exact Sym2.mem_mk_right _ _
    exact (mem_incident.mp hf).2
  have hle := (card_le_card hsub).trans ((incident_le _ _).trans (p.four _))
  rw [card_insert_of_notMem (fun h => hn (mem_incident.mp h).1)] at hle
  omega

lemma thin_end {e : G.edgeSet} (h : (contacts (conflictGraph G) p.U e).card = 24)
    (hx : x ∈ e.val) : ¬TriangularVertex G x := by
  obtain ⟨y,hxy,rfl⟩ := Hub.edge_at hx
  have hcap : ∑ _ ∈ rim (site hxy), 4 ≤ (24 : ℕ) := by
    rw [sum_const,smul_eq_mul]
    have := rim_size p.four (site hxy)
    omega
  have hs := saturate_rim 24 h.ge (fun _ => 4)
    (fun z _ => (incident_le _ _).trans (p.four z)) hcap
  rintro ⟨a,b,ha,hb,hab⟩
  have small (z : V) (hz : G.Adj x z) (hne : z ≠ y) (ht : TriangularVertex G z) : False := by
    have hr : z ∈ rim (site hxy) := mem_rim.mpr
      ⟨fun hm => (site_mem.mp hm).elim hz.ne.symm hne,x,Sym2.mem_mk_left _ _,hz⟩
    have h' := hs.2.2 _ hr
    have := p.active.triangle_rank p.four ht
    omega
  by_cases hy : a = y
  · exact small b hb (fun e => hab.ne (hy.trans e.symm)) ⟨x,a,hb.symm,hab.symm,ha⟩
  exact small a ha hy ⟨x,b,ha.symm,hab,hb⟩

def Thin (p : RedStar G) : Prop :=
  ∀ e ∈ p.Q, (contacts (conflictGraph G) p.U e).card = 24

variable {p}

lemma Thin.clean (h : p.Thin) (hm : Mark p.Q i x) : ¬TriangularVertex G i :=
  p.thin_end (h _ hm.mem) (Sym2.mem_mk_left _ _)

lemma Thin.no_square (h : p.Thin) (hm : Mark p.Q i x) (sq : Square G i x y z) : False := by
  have ho : site sq.wz ∈ oppositeSites (site hm.adj) :=
    mem_filter.mpr ⟨mem_univ _,opposite_sites sq⟩
  have := card_pos.mpr (show (oppositeSites (site hm.adj)).Nonempty from ⟨_,ho⟩)
  have := card_le_card (contacts_mono (conflictGraph G) (subset_univ p.U) (site hm.adj))
  have := h _ hm.mem
  have := squares_bound p.four (site hm.adj)
  omega

lemma Thin.single (h : p.Thin) (a : p.Leg i x) : p.Single i x := by
  intro j hj hjx
  by_contra hn
  exact h.no_square a.red (p.square_of_two a.row hj (Ne.symm hn) a.away a.adj hjx).next

lemma Thin.avoid (h : p.Thin) (hi : i ∈ p.I) {j x : V} (hj : j ∈ p.rows)
    (hx : x ≠ p.root) (hix : G.Adj i x) (hjx : G.Adj j x) : j = i := by
  by_contra hn
  exact h.no_square (p.in_I.mp hi)
    (p.square_of_two (mem_filter.mp hi).1 hj (Ne.symm hn) hx hix hjx)

lemma Thin.join (h : p.Thin) (a : p.Leg i x) (b : p.Leg j y) (hn : i ≠ j) :
    G.Adj x y := by
  obtain ⟨k,hk,_⟩ := p.two_rows
  exact a.two_singles b (h.single a) (h.single b) hn
    (no_triangle_edge (h.clean (p.in_I.mp hk)) (p.row.mp a.row) (p.row.mp b.row))

lemma Thin.near_bound (h : p.Thin) : p.near.card ≤ 3 := by
  rcases p.near.eq_empty_or_nonempty with he|⟨e,he⟩
  · simp [he]
  obtain ⟨i,x,a,rfl⟩ := p.leg_of_near he
  by_cases hall : p.near ⊆ incident p.near i
  · exact (card_le_card hall).trans (p.leg_card i a.row)
  obtain ⟨f,hf,hn⟩ := not_subset.mp hall
  obtain ⟨j,y,b,rfl⟩ := p.leg_of_near hf
  have hij : i ≠ j :=
    fun eq => hn (mem_incident.mpr ⟨hf,site_mem.mpr (.inl eq)⟩)
  have hxy := h.join a b hij
  have hs : p.near ⊆ {site a.adj,site b.adj} := by
    intro g hg
    obtain ⟨k,z,c,rfl⟩ := p.leg_of_near hg
    rw [mem_insert,mem_singleton]
    by_cases hki : k = i
    · subst k
      have hzy := h.join c b hij
      have hzx : z = x := by
        by_contra hn'
        exact h.no_square c.red ⟨c.adj,hzy,hxy.symm,a.adj.symm,a.disjoint_rows b,hn'⟩
      exact .inl (site_eq_iff.mpr (.inl ⟨rfl,hzx⟩))
    by_cases hkj : k = j
    · subst k
      have hzx := h.join c a hij.symm
      have hzy : z = y := by
        by_contra hn'
        exact h.no_square c.red ⟨c.adj,hzx,hxy,b.adj.symm,b.disjoint_rows a,hn'⟩
      exact .inr (site_eq_iff.mpr (.inl ⟨rfl,hzy⟩))
    exact (h.clean c.red.rev ⟨x,y,h.join c a hki,h.join c b hkj,hxy⟩).elim
  have := card_le_card hs
  have := card_pair_eq_one_or_two (a := site a.adj) (b := site b.adj)
  omega

end ErdosNesetrilDelta4.RedStar
