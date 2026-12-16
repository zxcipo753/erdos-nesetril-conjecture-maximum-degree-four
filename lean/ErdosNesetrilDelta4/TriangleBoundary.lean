module

public import ErdosNesetrilDelta4.Rim
public import ErdosNesetrilDelta4.TriangleLists

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma incident_missing (h : ∀ v, G.degree v ≤ 4) {x : V} {U : Finset G.edgeSet}
    {e f : G.edgeSet} (he : x ∈ e.val) (hf : x ∈ f.val) (hne : e ≠ f)
    (hne₁ : e ∉ U) (hne₂ : f ∉ U) : (incident U x).card ≤ 2 := by
  have hu : insert e (insert f (incident U x)) ⊆ incident (insert e (insert f U)) x := by
    intro g hg
    rw [mem_incident]
    simp only [mem_insert, mem_incident] at hg ⊢
    grind
  have hl := (card_le_card hu).trans ((incident_le _ x).trans (h x))
  have he' : e ∉ insert f (incident U x) := by simp [hne, mem_incident, hne₁]
  have hf' : f ∉ incident U x := fun k => hne₂ (mem_incident.mp k).1
  rw [card_insert_of_notMem he', card_insert_of_notMem hf'] at hl
  omega

omit [Fintype V] [DecidableRel G.Adj] in
noncomputable def spokes (U : Finset G.edgeSet) (I : Finset V)
    (c : G.edgeSet → Palette) : Finset Palette :=
  I.biUnion fun x => (incident U x).image c

noncomputable def beyond (U : Finset G.edgeSet) (I : Finset V)
    (c : G.edgeSet → Palette) (x : V) : Finset Palette :=
  (G.neighborFinset x \ I).biUnion fun z => (incident (U \ incident U x) z).image c

lemma beyond_card (h : ∀ v, G.degree v ≤ 4) (U : Finset G.edgeSet) (I : Finset V)
    (c : G.edgeSet → Palette) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hne : y ≠ z) (hy : y ∈ I) (hz : z ∈ I) : (beyond U I c x).card ≤ 6 := by
  have hsub : {y,z} ⊆ G.neighborFinset x ∩ I := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy,hy⟩
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxz,hz⟩
  have htwo : (G.neighborFinset x \ I).card ≤ 2 := by
    have h1 := card_le_card hsub
    rw [card_pair hne] at h1
    have h2 := card_sdiff_add_card (G.neighborFinset x) I
    have h3 := card_union_add_card_inter (G.neighborFinset x) I
    rw [card_neighborFinset_eq_degree] at h3
    have := h x
    omega
  unfold beyond
  refine card_biUnion_le.trans ?_
  have step (w : V) (hw : w ∈ G.neighborFinset x \ I) :
      ((incident (U \ incident U x) w).image c).card ≤ 3 := by
    apply card_image_le.trans
    have hxw := (G.mem_neighborFinset x w).mp (mem_sdiff.mp hw).1
    let S := incident (U \ incident U x) w
    have hn : site hxw ∉ S := by
      intro he
      obtain ⟨hu,hno⟩ := mem_sdiff.mp (mem_incident.mp he).1
      exact hno (mem_incident.mpr ⟨hu, Sym2.mem_mk_left _ _⟩)
    have hs : insert (site hxw) S ⊆ incident (insert (site hxw) U) w := by
      intro e he
      rcases mem_insert.mp he with rfl | ht
      · exact mem_incident.mpr ⟨mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
      obtain ⟨hu,hw'⟩ := mem_incident.mp ht
      exact mem_incident.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hu).1,hw'⟩
    have hv := (card_le_card hs).trans ((incident_le _ w).trans (h w))
    rw [card_insert_of_notMem hn] at hv
    change S.card ≤ 3
    omega
  refine (sum_le_sum step).trans ?_
  rw [sum_const, smul_eq_mul]
  omega

lemma boundary_forbidden (U : Finset G.edgeSet) (I : Finset V)
    (c : G.edgeSet → Palette) {x y : V} (hxy : G.Adj x y) (hx : x ∈ I) (hy : y ∈ I)
    (i : Palette) (hi : i ∉ available (conflictGraph G) U c (site hxy)) :
    i ∈ spokes U I c ∪ (beyond U I c x ∪ beyond U I c y) := by
  have him : i ∈ (contacts (conflictGraph G) U (site hxy)).image c := by
    by_contra hn
    exact hi (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
  obtain ⟨f,hf,rfl⟩ := mem_image.mp him
  obtain ⟨hU,hconf⟩ := mem_contacts.mp hf
  by_cases hs : c f ∈ spokes U I c
  · exact mem_union_left _ hs
  have hout (z : V) (hz : z ∈ f.val) : z ∉ I := by
    intro hz'
    exact hs (mem_biUnion.mpr ⟨z,hz',mem_image.mpr ⟨f,mem_incident.mpr ⟨hU,hz⟩,rfl⟩⟩)
  obtain ⟨w,hr,hw⟩ := conflict_iff_hits.mp hconf
  have hb (v : V) (hv : v ∈ I) (hvw : G.Adj v w) : c f ∈ beyond U I c v := by
    have hn : f ∉ incident U v := fun hf' => hout v (mem_incident.mp hf').2 hv
    exact mem_biUnion.mpr
      ⟨w,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hvw,hout w hw⟩,
        mem_image.mpr ⟨f,mem_incident.mpr ⟨mem_sdiff.mpr ⟨hU,hn⟩,hw⟩,rfl⟩⟩
  obtain ⟨v,hv,hvw⟩ := (mem_rim.mp hr).2
  apply mem_union_right
  rcases site_mem.mp hv with rfl | rfl
  · exact mem_union_left _ (hb _ hx hvw)
  · exact mem_union_right _ (hb _ hy hvw)

theorem restore_triangle (h : ∀ v, G.degree v ≤ 4) {x y z : V} (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : G.Adj y z) {U : Finset G.edgeSet}
    {c : G.edgeSet → Palette} (hp : ProperOn (conflictGraph G) U c)
    (hd : Disjoint {site hxy, site hxz, site hyz} U) :
    ∃ d, ProperOn (conflictGraph G) (U ∪ {site hxy, site hxz, site hyz}) d ∧
      ∀ e ∈ U, d e = c e := by
  let I : Finset V := {x,y,z}
  have hx : x ∈ I := by simp [I]
  have hy : y ∈ I := by simp [I]
  have hz : z ∈ I := by simp [I]
  have h₁ : site hxy ≠ site hxz := fun k => (site_eq_iff.mp k).elim
    (fun e => hyz.ne e.2) (fun e => hxz.ne e.1)
  have h₂ : site hxy ≠ site hyz := by simp [site_eq_iff, hxy.ne, hxz.ne]
  have h₃ : site hxz ≠ site hyz := by simp [site_eq_iff, hxy.ne, hxz.ne]
  have ha : site hxy ∉ U := disjoint_left.mp hd (by simp)
  have hb : site hxz ∉ U := disjoint_left.mp hd (by simp)
  have hc : site hyz ∉ U := disjoint_left.mp hd (by simp)
  have hs : (spokes U I c).card ≤ 6 := by
    have hs' (w : V) (hw : w ∈ I) : ((incident U w).image c).card ≤ 2 := by
      apply card_image_le.trans
      simp only [I,mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact incident_missing h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) h₁ ha hb
      · exact incident_missing h (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) h₂ ha hc
      · exact incident_missing h (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) h₃ hb hc
    have hi : I.card = 3 := card_triple_eq_three_iff.mpr ⟨hxy.ne,hxz.ne,hyz.ne⟩
    refine card_biUnion_le.trans ((sum_le_sum hs').trans ?_)
    simp only [sum_const, smul_eq_mul, hi, Nat.reduceMul, le_refl]
  obtain ⟨f,hinj,hf⟩ := triangle_lists h₁ h₂ h₃ (available (conflictGraph G) U c) hs
    (beyond_card h U I c hxy hxz hyz.ne hy hz)
    (beyond_card h U I c hxy.symm hyz hxz.ne hx hz)
    (beyond_card h U I c hxz.symm hyz.symm hxy.ne hx hy)
    (boundary_forbidden U I c hxy hx hy) (boundary_forbidden U I c hxz hx hz)
    (boundary_forbidden U I c hyz hy hz)
  exact hp.extend_block hd f hf (fun _ _ hadj eq => hadj.ne (congrArg Subtype.val (hinj eq)))

end ErdosNesetrilDelta4
