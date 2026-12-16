module

public import ErdosNesetrilDelta4.HubTerminals

@[expose] public section

namespace ErdosNesetrilDelta4.Hub.Frame

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (p : Frame G) (c : G.edgeSet → Palette) {x y i : V}

lemma exterior_colors {e : G.edgeSet} (he : e ∈ p.E) (hx : x ∈ e.val) :
    c e ∈ p.colors c x := mem_image_of_mem c (mem_incident.mpr ⟨he,hx⟩)

lemma list_palette (e : G.edgeSet) (he : e ∈ p.M) :
    available (conflictGraph G) p.E c e ⊆ univ \ p.C c := by
  obtain ⟨i,hi,x,_,h,rfl⟩ := p.spoke he
  intro r hr
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hc
  obtain ⟨z,hz,hc⟩ := mem_biUnion.mp (p.C_sub c hi hc)
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hc
  obtain ⟨hf,hz'⟩ := mem_incident.mp hf
  have hn : site h ≠ f := by
    rintro rfl
    exact (p.exterior_free hf (Sym2.mem_mk_left _ _)).2 hi
  exact available_iff.mp hr _ hf
    ⟨hn,i,Sym2.mem_mk_left _ _,z,hz',.inr (p.tip_adj hz)⟩ rfl

lemma tip_diff (hi : i ∈ p.rows) (hy : y ∈ p.T) :
    (p.colors c y \ p.D c i).card ≤ 6 - (p.C c).card := by
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  have hsub : p.colors c y \ p.D c i ⊆ p.D c j \ p.C c := by
    intro r hr
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y,hy,hr⟩,fun h => hn (p.C_sub c hi h)⟩
  refine (card_le_card hsub).trans ?_
  rw [card_sdiff_of_subset (p.C_sub c hj)]
  exact Nat.sub_le_sub_right (p.D_bound c hj) _

lemma other_diff (hx : x ∈ p.tips i) (hy : G.Adj x y) :
    (p.colors c y \ p.D c i).card ≤ 3 := by
  let f := site hy
  let B := (incident (univ : Finset G.edgeSet) y).erase f
  have hsub : p.colors c y \ p.D c i ⊆ B.image c := by
    intro r hr
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    obtain ⟨he,hye⟩ := mem_incident.mp he
    have hne : e ≠ f := by
      intro heq
      have hx' : x ∈ e.val := heq.symm ▸ (show x ∈ f.val from Sym2.mem_mk_left _ _)
      exact hn (mem_biUnion.mpr ⟨x,hx,p.exterior_colors c he hx'⟩)
    exact mem_image_of_mem c (mem_erase.mpr ⟨hne,mem_incident.mpr ⟨mem_univ _,hye⟩⟩)
  have hf : f ∈ incident (univ : Finset G.edgeSet) y :=
    mem_incident.mpr ⟨mem_univ _,Sym2.mem_mk_right _ _⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  unfold B
  rw [card_erase_of_mem hf]
  exact Nat.sub_le_sub_right ((incident_le _ y).trans (p.four y)) 1

lemma list_size (hi : i ∈ p.rows) (hx : x ∈ p.tips i) :
    let s := (contacts G p.T x).card
    s ≤ 3 ∧ 20 ≤ (available (conflictGraph G) p.E c (site (p.tip_adj hx))).card +
      6 + s*(6 - (p.C c).card) + (3-s)*3 := by
  let Y := contacts G p.T x
  let B := (G.neighborFinset x).erase i
  let L := fun y => p.colors c y \ p.D c i
  let A := (contacts (conflictGraph G) p.E (site (p.tip_adj hx))).image c
  have hb : B.card = 3 := by
    unfold B
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (p.tip_adj hx).symm),
      card_neighborFinset_eq_degree,p.reg]
  have hsub : Y ⊆ B := by
    intro y hy
    obtain ⟨hy,ha⟩ := mem_contacts.mp hy
    exact mem_erase.mpr ⟨fun he => p.tip_not_row hy (he.symm ▸ hi),
      (G.mem_neighborFinset _ _).mpr ha⟩
  have hd := card_biUnion_le_card_mul Y L (6 - (p.C c).card)
    (fun _ hy => p.tip_diff c hi (mem_contacts.mp hy).1)
  have ho := card_biUnion_le_card_mul (B \ Y) L 3 (fun _ hy =>
    p.other_diff c hx ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_sdiff.mp hy).1).2))
  rw [card_sdiff_of_subset hsub,hb] at ho
  have ha : A ⊆ p.D c i ∪ Y.biUnion L ∪ (B \ Y).biUnion L := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    obtain ⟨he,hconf⟩ := mem_contacts.mp he
    obtain ⟨z,hz,hze⟩ := conflict_iff_hits.mp hconf
    have hcol := p.exterior_colors c he hze
    by_cases hm : c e ∈ p.D c i
    · exact mem_union_left _ (mem_union_left _ hm)
    have hL : c e ∈ L z := mem_sdiff.mpr ⟨hcol,hm⟩
    rw [rim_of_site] at hz
    rcases mem_union.mp hz with hz|hz
    · exact (hm (mem_biUnion.mpr ⟨z,mem_sdiff.mpr
        ⟨(mem_erase.mp hz).2,(p.exterior_free he hze).1⟩,hcol⟩)).elim
    by_cases hzy : z ∈ Y
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨z,hzy,hL⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨hz,hzy⟩,hL⟩)
  have := (card_le_card ha).trans (card_union_le _ _)
  have := card_union_le (p.D c i) (Y.biUnion L)
  have := p.D_bound c hi
  refine ⟨(card_le_card hsub).trans hb.le,?_⟩
  change 20 ≤ (univ \ A).card + 6 + Y.card*(6-(p.C c).card) + (3-Y.card)*3
  rw [card_univ_sdiff,Fintype.card_fin]
  omega

lemma savings :
    Seed (conflictGraph G) p.M (available (conflictGraph G) p.E c)
      (p.rows.card + (p.C c).card - 8) := by
  let L := available (conflictGraph G) p.E c
  let P := (univ : Finset Palette) \ p.C c
  have hk := p.k
  have hm := p.M_card
  have hp : P.card = 20 - (p.C c).card := by unfold P; rw [card_univ_sdiff,Fintype.card_fin]
  have hb := p.C_bound c
  by_cases small : p.rows.card + (p.C c).card ≤ 8
  · rw [Nat.sub_eq_zero_of_le small]
    exact Seed.empty _ _ _
  have hu := p.unique_tips c (by omega)
  by_cases h5 : (p.C c).card = 5
  · have hsize (e : G.edgeSet) (he : e ∈ p.M) :
        2*(contacts (conflictGraph G) p.M e).card + 3 ≤ (L e).card := by
      obtain ⟨i,hi,x,hx,h,rfl⟩ := p.spoke he
      have hlist := p.list_size c hi hx
      dsimp only at hlist
      rw [h5] at hlist
      have := p.rank_max hu hi hx
      unfold L
      omega
    obtain ⟨x,hx,y,hy,hn,hxy,r,hr,hr'⟩ := first_repeat _ p.M L P (p.list_palette c) p.rank_min
      (.inl ⟨by omega,by omega,hsize⟩)
    rw [show p.rows.card + (p.C c).card - 8 = 1 by omega]
    exact Seed.pair hx hy hn hxy hr hr'
  have h6 : (p.C c).card = 6 := by omega
  have hsize (e : G.edgeSet) (he : e ∈ p.M) :
      3*(contacts (conflictGraph G) p.M e).card + 2 ≤ (L e).card := by
    obtain ⟨i,hi,x,hx,h,rfl⟩ := p.spoke he
    have hlist := p.list_size c hi hx
    dsimp only at hlist
    rw [h6] at hlist
    have := p.rank_max hu hi hx
    unfold L
    omega
  rcases hk with h3|h4
  · obtain ⟨x,hx,y,hy,hn,hxy,r,hr,hr'⟩ := first_repeat _ p.M L P (p.list_palette c) p.rank_min
      (.inr ⟨by omega,by omega,hsize⟩)
    rw [show p.rows.card + (p.C c).card - 8 = 1 by omega]
    exact Seed.pair hx hy hn hxy hr hr'
  · rw [show p.rows.card + (p.C c).card - 8 = 2 by omega]
    exact repeat_twice _ p.M L P (p.list_palette c) p.rank_min (by omega) (by omega) hsize

end ErdosNesetrilDelta4.Hub.Frame
