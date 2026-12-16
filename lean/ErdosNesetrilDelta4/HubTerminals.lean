module

public import ErdosNesetrilDelta4.HubExterior

@[expose] public section

namespace ErdosNesetrilDelta4.Hub.Frame

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (p : Frame G) {x y i j : V}

def UniqueTips : Prop :=
  ∀ ⦃i⦄, i ∈ p.rows → ∀ ⦃j⦄, j ∈ p.rows → ∀ ⦃x⦄, x ∈ p.tips i → x ∈ p.tips j → i = j

lemma tip_not_row (hx : x ∈ p.T) : x ∉ p.rows := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact p.tip_free hi hx

lemma double_bound (c : G.edgeSet → Palette) (hi : i ∈ p.rows) (hj : j ∈ p.rows)
    (hne : i ≠ j) (hx : x ∈ p.tips i) (hy : x ∈ p.tips j) :
    (p.colors c x).card ≤ 2 := by
  have hn : site (p.tip_adj hx) ≠ site (p.tip_adj hy) := by
    rw [ne_eq, site_eq_iff]
    have := (p.tip_adj hx).ne
    grind
  have miss {r : V} (hr : r ∈ p.rows) (h : G.Adj r x) : site h ∉ p.E := by
    intro hm
    exact (p.exterior_free hm (Sym2.mem_mk_left _ _)).2 hr
  exact card_image_le.trans (incident_missing p.four (Sym2.mem_mk_right _ _)
    (Sym2.mem_mk_right _ _) hn (miss hi _) (miss hj _))

lemma unique_tips (c : G.edgeSet → Palette) (h : 8 < p.rows.card + (p.C c).card) :
    p.UniqueTips := by
  intro i hi j hj x hx hy
  by_contra hn
  have h₂ := p.double_bound c hi hj hn hx hy
  have hle := card_le_card (p.C_sub c hi)
  have hrest := card_biUnion_le_card_mul ((p.tips i).erase x) (p.colors c) 3
    (fun _ hz => p.color_bound c (p.tip_adj (mem_erase.mp hz).2).symm (.inr hi))
  rw [card_erase_of_mem hx,p.tips_card hi] at hrest
  have hu : p.D c i = p.colors c x ∪ ((p.tips i).erase x).biUnion (p.colors c) := by
    unfold D
    rw [← biUnion_insert,insert_erase hx]
  rw [hu] at hle
  have h5 := hle.trans (card_union_le _ _)
  have hk := p.k
  have h4 : p.rows.card = 4 := by omega
  let J := G.neighborFinset i ∩ G.neighborFinset j
  have hsub : insert x p.hubs ⊆ J := by
    intro z hz
    unfold J
    rw [mem_inter,
      mem_neighborFinset,mem_neighborFinset]
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨p.tip_adj hx,p.tip_adj hy⟩
    exact ⟨(p.link hz hi).symm,(p.link hz hj).symm⟩
  have hm := card_le_card hsub
  rw [card_insert_of_notMem (mem_sdiff.mp hx).2,p.two] at hm
  have hge : p.rows.card ≤ J.card := p.least i j hn hm
  have heq : J = G.neighborFinset i :=
    eq_of_subset_of_card_le inter_subset_left (by rw [card_neighborFinset_eq_degree,p.reg]; omega)
  have hb : ∀ z ∈ p.tips i, z ∈ p.tips j := by
    intro z hz
    obtain ⟨hz,hnz⟩ := mem_sdiff.mp hz
    rw [← heq] at hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2,hnz⟩
  have hsmall := card_biUnion_le_card_mul (p.tips i) (p.colors c) 2
    (fun z hz => p.double_bound c hi hj hn hz (hb z hz))
  rw [p.tips_card hi] at hsmall
  have hf : (p.C c).card ≤ 2*2 := (card_le_card (p.C_sub c hi)).trans hsmall
  omega

lemma tip_star (hu : p.UniqueTips) (hx : x ∈ p.T) : (incident p.M x).card ≤ 1 := by
  have hn := p.tip_not_row hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  have only (e : G.edgeSet) (he : e ∈ incident p.M x) : e = site (p.tip_adj hx) := by
    obtain ⟨hm,he⟩ := mem_incident.mp he
    obtain ⟨j,hj,y,hy,h,rfl⟩ := p.spoke hm
    rcases site_mem.mp he with he|he
    · exact (hn (he.symm ▸ hj)).elim
    subst y
    exact site_eq_iff.mpr (.inl ⟨hu hj hi hy hx,rfl⟩)
  exact card_le_one.mpr fun e he f hf => (only e he).trans (only f hf).symm

lemma spoke_rank (hi : i ∈ p.rows)
    {h : G.Adj i x} (hm : site h ∈ p.M) :
    (contacts (conflictGraph G) (p.E ∪ p.M) (site h)).card < 20 := by
  let A := contacts (conflictGraph G) (p.E ∪ p.M) (site h)
  have ha : ∀ e ∈ p.E ∪ p.M, e ∉ p.H := by
    intro e he'
    rcases mem_union.mp he' with he'|he'
    · exact fun h' => (mem_sdiff.mp he').2 (mem_union_left _ h')
    exact (mem_sdiff.mp he').2
  have hd : Disjoint A p.H :=
    disjoint_left.mpr fun _ hk => ha _ (mem_contacts.mp hk).1
  have hsub : A ∪ p.H ⊆ contacts (conflictGraph G) univ (site h) := by
    intro e het
    refine mem_contacts.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp het with het|het
    · exact (mem_contacts.mp het).2
    obtain ⟨s,hs,hse⟩ := mem_touch.mp het
    exact ⟨fun eq => (mem_sdiff.mp hm).2 (eq.symm ▸ het),i,Sym2.mem_mk_left _ _,
      s,hse,.inr (p.link hs hi).symm⟩
  have hle := (card_le_card hsub).trans (conflict_bound p.four _ _)
  rw [card_union_of_disjoint hd,p.H_card] at hle
  change A.card < 20
  omega

lemma greedy_rank (e : G.edgeSet) (he : e ∈ p.M) :
    (contacts (conflictGraph G) (p.E ∪ p.M) e).card < 20 := by
  obtain ⟨i,hi,x,_,h,rfl⟩ := p.spoke he
  exact p.spoke_rank hi he

lemma mate (hi : i ∈ p.rows) (hx : x ∈ p.tips i) :
    ∃ y ∈ p.tips i, y ≠ x ∧ ∀ z ∈ p.tips i, z ≠ x → z = y := by
  have he : ((p.tips i).erase x).card = 1 := by rw [card_erase_of_mem hx,p.tips_card hi]
  obtain ⟨y,hy⟩ := card_eq_one.mp he
  have hm : y ∈ (p.tips i).erase x := by simp [hy]
  exact ⟨y,(mem_erase.mp hm).2,(mem_erase.mp hm).1,
    fun _ hz hne => mem_singleton.mp (hy ▸ mem_erase.mpr ⟨hne,hz⟩)⟩

lemma rank_min (e : G.edgeSet) (he : e ∈ p.M) :
    1 ≤ (contacts (conflictGraph G) p.M e).card := by
  obtain ⟨i,hi,x,hx,h,rfl⟩ := p.spoke he
  obtain ⟨y,hy,hn,_⟩ := p.mate hi hx
  have hne : site h ≠ site (p.tip_adj hy) := by
    rw [ne_eq, site_eq_iff]
    have := h.ne
    grind
  exact card_pos.mpr ⟨_,mem_contacts.mpr ⟨p.spoke_mem hi hy,
    conflict_of_incident hne (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)⟩⟩

lemma rank_max (hu : p.UniqueTips) (hi : i ∈ p.rows) (hx : x ∈ p.tips i) :
    (contacts (conflictGraph G) p.M (site (p.tip_adj hx))).card ≤
      1 + (contacts G p.T x).card := by
  obtain ⟨y,hy,_,only⟩ := p.mate hi hx
  let Y := contacts G p.T x
  let m := site (p.tip_adj hy)
  have hs : contacts (conflictGraph G) p.M (site (p.tip_adj hx)) ⊆
      insert m (Y.biUnion (incident p.M)) := by
    intro e he
    obtain ⟨hm,ha⟩ := mem_contacts.mp he
    obtain ⟨j,hj,z,hz,h,rfl⟩ := p.spoke hm
    by_cases hij : i = j
    · subst j
      have hn : z ≠ x := fun eq => ha.ne (site_eq_iff.mpr (.inl ⟨rfl,eq.symm⟩))
      exact mem_insert.mpr (.inl (site_eq_iff.mpr (.inl ⟨rfl,only _ hz hn⟩)))
    have hzx : z ≠ x := by
      rintro rfl
      exact hij (hu hi hj hx hz)
    have hiz : ¬G.Adj i z := by
      intro h'
      exact hij (hu hi hj (mem_sdiff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr h',(mem_sdiff.mp hz).2⟩) hz)
    have hxj : ¬G.Adj x j := by
      intro h'
      exact hij (hu hi hj hx (mem_sdiff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr h'.symm,(mem_sdiff.mp hx).2⟩))
    have hxz : G.Adj x z := by
      obtain ⟨_,u,hu',v,hv,hc⟩ := ha
      have := p.row_ind i hi j hj
      have h₁ : i ≠ z := fun eq => p.tip_free hj hz (eq ▸ hi)
      have h₂ : x ≠ j := fun eq => p.tip_free hi hx (eq.symm ▸ hj)
      rw [site_mem] at hu' hv
      grind
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨z,mem_contacts.mpr ⟨mem_biUnion.mpr ⟨j,hj,hz⟩,hxz⟩,
        mem_incident.mpr ⟨hm,Sym2.mem_mk_right _ _⟩⟩)
  have hle := (card_le_card hs).trans (card_insert_le _ _)
  have h' := card_biUnion_le_card_mul Y (incident p.M) 1
    (fun _ hz => p.tip_star hu (mem_contacts.mp hz).1)
  change _ ≤ 1 + Y.card
  omega

end ErdosNesetrilDelta4.Hub.Frame
