module

public import ErdosNesetrilDelta4.HubSpokes

@[expose] public section

namespace ErdosNesetrilDelta4.Hub

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Frame

variable (p : Frame G)

noncomputable def prior := p.E ∪ p.M ∪ p.F
noncomputable def centers := p.H ∩ p.R

lemma end_rank (e : G.edgeSet) (he : e ∈ p.F) :
    (contacts (conflictGraph G) p.prior e).card < 20 := by
  have hf := p.F_card
  have hk := p.k
  have hm := p.M_card
  have hpos := card_pos.mpr (show p.F.Nonempty from ⟨e,he⟩)
  obtain ⟨hh,hr⟩ := mem_sdiff.mp he
  obtain ⟨s,hs,hse⟩ := mem_touch.mp hh
  obtain ⟨x,h,rfl⟩ := edge_at hse
  have hx : x ∉ p.rows := fun hx => hr (site_touch.mpr (.inr hx))
  have hall : (G.neighborFinset s).erase x ⊆ p.rows := by
    apply ge_of_eq
    apply eq_of_subset_of_card_le
    · intro i hi
      exact mem_erase.mpr ⟨fun h' => hx (h' ▸ hi),p.rows_sub hs hi⟩
    have := rim_side h
    rw [p.reg] at this
    omega
  let B := (G.neighborFinset x).erase s
  have hb : B.card = 3 := by
    have h' := rim_side h.symm
    rw [p.reg] at h'
    unfold B
    omega
  have hsub : contacts (conflictGraph G) p.prior (site h) ⊆
      B.biUnion (incident p.E) ∪ p.M ∪ p.F.erase (site h) := by
    intro f hf'
    obtain ⟨hf',ha⟩ := mem_contacts.mp hf'
    rcases mem_union.mp hf' with hf'|hf'
    · apply mem_union_left
      rcases mem_union.mp hf' with hf'|hf'
      · obtain ⟨z,hz,hzf⟩ := conflict_iff_hits.mp ha
        rw [rim_of_site] at hz
        have hz' := (mem_union.mp hz).resolve_left (fun k => (p.exterior_free hf' hzf).2 (hall k))
        exact mem_union_left _ (mem_biUnion.mpr ⟨z,hz',mem_incident.mpr ⟨hf',hzf⟩⟩)
      exact mem_union_right _ hf'
    exact mem_union_right _ (mem_erase.mpr ⟨ha.ne.symm,hf'⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have := card_union_le (B.biUnion (incident p.E)) p.M
  have hE := card_biUnion_le_card_mul B (incident p.E) 4
    (fun z _ => (incident_le _ _).trans (p.four z))
  rw [card_erase_of_mem he] at hle
  omega

lemma partition : p.prior ∪ p.centers = univ ∧ Disjoint p.centers p.prior := by
  constructor
  · ext e
    simp only [prior,centers,E,M,F,mem_union,mem_inter,mem_sdiff,mem_univ]
    tauto
  · rw [Finset.disjoint_left]
    intro e
    simp only [prior,centers,E,M,F,mem_union,mem_inter,mem_sdiff,mem_univ]
    tauto

lemma index (e : p.centers) :
    ∃ z ∈ p.rows ×ˢ p.hubs, e.val.val = s(z.1,z.2) := by
  obtain ⟨hh,hr⟩ := mem_inter.mp e.property
  obtain ⟨s,hs,hse⟩ := mem_touch.mp hh
  obtain ⟨i,hi,hie⟩ := mem_touch.mp hr
  exact ⟨(i,s),mem_product.mpr ⟨hi,hs⟩,
    (Sym2.mem_and_mem_iff (p.link hs hi).ne.symm).mp ⟨hie,hse⟩⟩

lemma center_available {d c : G.edgeSet → Palette} (he : ∀ f ∈ p.E, d f = c f)
    {e : G.edgeSet} {i s : V} (hi : i ∈ p.rows) (hs : s ∈ p.hubs) (hv : e.val = s(i,s))
    {r : Palette} (hr : r ∈ centerList ((p.M ∪ p.F).image d) (p.D c) (p.Z c) (i,s)) :
    r ∈ available (conflictGraph G) p.prior d e := by
  have hn : r ∉ (p.M ∪ p.F).image d ∪ p.D c i ∪ p.Z c s := (mem_sdiff.mp hr).2
  apply available_iff.mpr
  intro f hf ha heq
  subst r
  apply hn
  by_cases hm : f ∈ p.M ∪ p.F
  · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem d hm))
  have hf' : f ∈ p.E := by
    unfold prior at hf
    rw [union_assoc] at hf
    exact (mem_union.mp hf).resolve_right hm
  rw [he f hf']
  have hsite : e = site (p.link hs hi).symm := Subtype.ext hv
  rw [hsite] at ha
  obtain ⟨x,hx,hxf⟩ := conflict_iff_hits.mp ha
  have hfree := p.exterior_free hf' hxf
  have hc := p.exterior_colors c hf' hxf
  rw [rim_of_site] at hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨x,mem_sdiff.mpr ⟨(mem_erase.mp hx).2,hfree.1⟩,hc⟩))
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨(mem_erase.mp hx).2,hfree.2⟩,hc⟩)

theorem rebuild {c : G.edgeSet → Palette} (hc : ProperOn (conflictGraph G) p.E c)
    (hz : (p.Z c p.a ∩ p.Z c p.b).card ≤ 4-p.rows.card) :
    ∃ d, ProperOn (conflictGraph G) univ d ∧ ∀ e ∈ p.E, d e = c e := by
  have hd : Disjoint p.M p.E := by
    apply Finset.disjoint_left.mpr
    intro e hm he
    exact (mem_sdiff.mp he).2 (mem_union_right _ (mem_sdiff.mp hm).1)
  obtain ⟨b,hb,hbe,hcount⟩ := Seed.complete hc p.greedy_rank hd (p.savings c)
  obtain ⟨d,hp,hde⟩ := fill (M := p.F) hb p.end_rank
  have he : ∀ e ∈ p.E, d e = c e :=
    fun _ h => (hde _ (mem_union_left _ h)).trans (hbe _ h)
  let A := (p.M ∪ p.F).image d
  have ha : A.card ≤ 8 ∧ A.card + (p.C c).card ≤ 16-p.rows.card := by
    have hM : p.M.image d = p.M.image b := image_congr (fun _ hm => hde _ (mem_union_right _ hm))
    have hle : A.card ≤ (p.M.image b).card + (p.F.image d).card := by
      unfold A
      rw [image_union,hM]
      exact card_union_le _ _
    have hf : (p.F.image d).card ≤ p.F.card := card_image_le
    have := p.F_card
    have := p.M_card
    have := p.k
    omega
  obtain ⟨f,hf,hl⟩ := center_hall p.rows p.ne A (p.D c) (p.Z c) p.k ha.1
    (fun _ hi => p.D_bound c hi) (fun _ hs => p.Z_bound c hs) hz ha.2
  choose g hg hval using p.index
  have good (e : p.centers) : f (g e) ∈ available (conflictGraph G) p.prior d e :=
    p.center_available he (mem_product.mp (hg e)).1 (mem_product.mp (hg e)).2
      (hval e) (hl _ (hg e))
  have distinct (e e' : p.centers) (hadj : (conflictGraph G).Adj e.val e'.val) :
      f (g e) ≠ f (g e') := by
    intro h
    have hgg := hf (hg e) (hg e') h
    apply hadj.ne
    apply Subtype.ext
    rw [hval e,hval e',hgg]
  obtain ⟨d',hd',hkeep⟩ := hp.extend_block p.partition.2 (fun e => f (g e)) good distinct
  change ProperOn (conflictGraph G) (p.prior ∪ p.centers) d' at hd'
  rw [p.partition.1] at hd'
  refine ⟨d',hd',?_⟩
  intro e he'
  exact (hkeep _ (mem_union_left _ (mem_union_left _ he'))).trans (he _ he')

lemma local_size : (univ \ p.E).card ≤ 16 := by
  have he : univ \ p.E = p.H ∪ p.M := by
    ext e
    simp only [E,M,mem_sdiff,mem_univ,mem_union]
    tauto
  rw [he]
  have := card_union_le p.H p.M
  have := p.H_card
  have := p.M_card
  have := p.k
  omega

theorem restore (h : Strong20 p.bridge) : Strong20 G := by
  obtain ⟨c,hc,hz⟩ := p.exterior h
  obtain ⟨d,hd,_⟩ := p.rebuild hc hz
  exact ⟨hd.coloring.choose⟩

end Frame

theorem exclusion (m : MinimalHost G) : NoHubs G := by
  intro a b hn
  by_contra! hh
  obtain ⟨U,hU⟩ := m.critical
  let P := fun k : ℕ => ∃ x y : V, x ≠ y ∧ 3 ≤ k ∧
    (G.neighborFinset x ∩ G.neighborFinset y).card = k
  have hex : ∃ k, P k := ⟨_,a,b,hn,hh,rfl⟩
  obtain ⟨x,y,hxy,h3,heq⟩ := Nat.find_spec hex
  have least (i j : V) (hij : i ≠ j) (h : 3 ≤ (G.neighborFinset i ∩ G.neighborFinset j).card) :
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤
      (G.neighborFinset i ∩ G.neighborFinset j).card := by
    rw [heq]
    exact Nat.find_min' hex ⟨i,j,hij,h,rfl⟩
  let p : Frame G := ⟨x,y,hxy,m.regular hU.toActive,U,hU.toActive,heq.symm ▸ h3,least⟩
  exact m.bad (p.restore (m.smaller _ p.bridge_bound (.inl (by
    rw [Fintype.card_subtype]
    simpa using p.outside_small))))

end ErdosNesetrilDelta4.Hub
