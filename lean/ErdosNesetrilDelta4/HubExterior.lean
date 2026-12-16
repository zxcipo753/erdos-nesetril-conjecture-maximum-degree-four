module

public import ErdosNesetrilDelta4.HubFrame

@[expose] public section

namespace ErdosNesetrilDelta4.Hub.Frame

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (p : Frame G) {x y z s i : V}

def outside := (univ : Finset V) \ (p.hubs ∪ p.rows)
noncomputable def colors (c : G.edgeSet → Palette) (x : V) := (incident p.E x).image c
noncomputable def D (c : G.edgeSet → Palette) (i : V) := (p.tips i).biUnion (p.colors c)
noncomputable def Z (c : G.edgeSet → Palette) (s : V) := (p.extra s).biUnion (p.colors c)
noncomputable def C (c : G.edgeSet → Palette) := coreColors p.rows (p.D c)

lemma outside_small : p.outside.card < Fintype.card V := by
  rw [← card_univ]
  apply card_lt_card
  apply (ssubset_iff_of_subset (subset_univ _)).mpr
  exact ⟨p.a,mem_univ _,fun h => (mem_sdiff.mp h).2 (mem_union_left _ p.a_mem)⟩

lemma outside_extra (hs : s ∈ p.hubs) (hx : x ∈ p.extra s) : x ∈ p.outside := by
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,?_⟩
  intro hm
  exact p.hub_ind _ hs _ ((mem_union.mp hm).resolve_right (mem_sdiff.mp hx).2) (p.extra_adj hx)

lemma extra_ne (hx : x ∈ p.extra p.a) (hy : y ∈ p.extra p.b) : x ≠ y := by
  rintro rfl
  exact (mem_sdiff.mp hx).2 (p.row_iff.mpr ⟨p.extra_adj hx,p.extra_adj hy⟩)

lemma outside_low (hs : s ∈ p.hubs) {w : (p.outside : Set V)} (hw : w.val ∈ p.extra s) :
    (G.induce (p.outside : Set V)).degree w ≤ 3 := by
  have hsub : contacts G p.outside w.val ⊆ (G.neighborFinset w.val).erase s := by
    intro i hi
    obtain ⟨hi,hadj⟩ := mem_contacts.mp hi
    exact mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hi).2 (mem_union_left _ (heq.symm ▸ hs)),
      (G.mem_neighborFinset _ _).mpr hadj⟩
  have hl := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (p.extra_adj hw).symm),
    card_neighborFinset_eq_degree,p.reg] at hl
  rw [contacts_degree_induce]
  exact hl

/-- The exterior graph, with the auxiliary join in the three-row case. -/
def bridge : SimpleGraph (p.outside : Set V) where
  Adj x y := G.Adj x.val y.val ∨
    (x.val ∈ p.extra p.a ∧ y.val ∈ p.extra p.b) ∨
    (y.val ∈ p.extra p.a ∧ x.val ∈ p.extra p.b)
  symm := ⟨by
    intro x y h
    rcases h with h|h|h
    · exact .inl h.symm
    · exact .inr (.inr h)
    · exact .inr (.inl h)⟩
  loopless := ⟨by
    intro x h
    rcases h with h|h|h
    · exact G.irrefl h
    · exact p.extra_ne h.1 h.2 rfl
    · exact p.extra_ne h.1 h.2 rfl⟩

instance : DecidableRel p.bridge.Adj := by
  intro x y
  change Decidable (G.Adj x.val y.val ∨
    (x.val ∈ p.extra p.a ∧ y.val ∈ p.extra p.b) ∨
    (y.val ∈ p.extra p.a ∧ x.val ∈ p.extra p.b))
  infer_instance

lemma sub_bridge : G.induce (p.outside : Set V) ≤ p.bridge := fun _ _ h => .inl h

lemma bridge_bound : ∀ z, p.bridge.degree z ≤ 4 := by
  let L := G.induce (p.outside : Set V)
  have low : ∀ z, L.degree z ≤ 4 := by
    intro z
    unfold L
    rw [contacts_degree_induce]
    exact (contacts_le_degree G _ _).trans (p.four _)
  rcases p.k with h3|h4
  · obtain ⟨x,hx⟩ := card_eq_one.mp
      (show (p.extra p.a).card = 1 by rw [p.extra_card p.a_mem,h3])
    obtain ⟨y,hy⟩ := card_eq_one.mp
      (show (p.extra p.b).card = 1 by rw [p.extra_card p.b_mem,h3])
    have hxa : x ∈ p.extra p.a := by simp [hx]
    have hyb : y ∈ p.extra p.b := by simp [hy]
    let a : (p.outside : Set V) := ⟨x,p.outside_extra p.a_mem hxa⟩
    let b : (p.outside : Set V) := ⟨y,p.outside_extra p.b_mem hyb⟩
    have hn : a ≠ b := fun he => p.extra_ne hxa hyb (congrArg Subtype.val he)
    have hdeg := addLink_bound (G := L) hn low
      (p.outside_low p.a_mem (w := a) hxa) (p.outside_low p.b_mem (w := b) hyb)
    have sub : p.bridge ≤ addLink L a b hn := by
      intro u v h
      rcases h with h|⟨hu,hv⟩|⟨hv,hu⟩
      · exact .inl h
      · rw [hx,mem_singleton] at hu
        rw [hy,mem_singleton] at hv
        exact .inr (.inl ⟨Subtype.ext hu,Subtype.ext hv⟩)
      · rw [hx,mem_singleton] at hv
        rw [hy,mem_singleton] at hu
        exact .inr (.inr ⟨Subtype.ext hu,Subtype.ext hv⟩)
    intro z
    exact (p.bridge.degree_le_of_le sub).trans (hdeg z)
  · have hempty : p.extra p.a = ∅ := card_eq_zero.mp (by rw [p.extra_card p.a_mem,h4])
    have sub : p.bridge ≤ L := by
      intro u v h
      rcases h with h|h|h
      · exact h
      · exact (notMem_empty _ (hempty ▸ h.1)).elim
      · exact (notMem_empty _ (hempty ▸ h.1)).elim
    intro z
    exact (p.bridge.degree_le_of_le sub).trans (low z)

lemma endpoints : ∀ e ∈ p.E, ∀ z ∈ e.val, z ∈ p.outside := by
  intro e he z hz
  obtain ⟨hn,hn'⟩ := p.exterior_free he hz
  exact mem_sdiff.mpr ⟨mem_univ _,fun hm => (mem_union.mp hm).elim hn hn'⟩

def Separated (c : G.edgeSet → Palette) : Prop :=
  ∀ e ∈ p.E, ∀ f ∈ p.E, e ≠ f → ∀ x ∈ e.val, ∀ y ∈ f.val,
    x = y ∨ G.Adj x y ∨ (x ∈ p.extra p.a ∧ y ∈ p.extra p.b) → c e ≠ c f

lemma of_separated {c : G.edgeSet → Palette} (h : p.Separated c) :
    ProperOn (conflictGraph G) p.E c ∧ (p.Z c p.a ∩ p.Z c p.b).card ≤ 4-p.rows.card := by
  constructor
  · rintro e he f hf ⟨hne,x,hx,y,hy,hxy⟩
    exact h _ he _ hf hne _ hx _ hy (hxy.imp_right Or.inl)
  have data (r : Palette) (hr : r ∈ p.Z c p.a ∩ p.Z c p.b) :
      ∃ x ∈ p.extra p.a, ∃ y ∈ p.extra p.b, ∃ e : G.edgeSet, e.val = s(x,y) ∧ c e = r := by
    obtain ⟨ha,hb⟩ := mem_inter.mp hr
    obtain ⟨x,hx,hxr⟩ := mem_biUnion.mp ha
    obtain ⟨y,hy,hyr⟩ := mem_biUnion.mp hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hxr
    obtain ⟨f,hf,heq⟩ := mem_image.mp hyr
    obtain ⟨he,hxe⟩ := mem_incident.mp he
    obtain ⟨hf,hyf⟩ := mem_incident.mp hf
    have he' : e = f := by
      by_contra hn
      exact h e he f hf hn x hxe y hyf (.inr (.inr ⟨hx,hy⟩)) heq.symm
    subst f
    exact ⟨x,hx,y,hy,e,(Sym2.mem_and_mem_iff (p.extra_ne hx hy)).mp ⟨hxe,hyf⟩,rfl⟩
  rcases p.k with h3|h4
  · rw [h3]
    apply card_le_one.mpr
    intro r hr t ht
    obtain ⟨x,hx,y,hy,e,he,rfl⟩ := data _ hr
    obtain ⟨z,hz,w,hw,f,hf,rfl⟩ := data _ ht
    have ha : (p.extra p.a).card ≤ 1 := by rw [p.extra_card p.a_mem,h3]
    have hb : (p.extra p.b).card ≤ 1 := by rw [p.extra_card p.b_mem,h3]
    rw [card_le_one_iff.mp ha hx hz,card_le_one_iff.mp hb hy hw] at he
    exact congrArg c (Subtype.ext (he.trans hf.symm))
  · apply le_of_not_gt
    intro hgt
    obtain ⟨r,hr⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hgt)
    obtain ⟨x,hx,_⟩ := data r hr
    have := card_pos.mpr (show (p.extra p.a).Nonempty from ⟨x,hx⟩)
    rw [p.extra_card p.a_mem,h4] at this
    omega

lemma exterior (hc : Strong20 p.bridge) :
    ∃ c : G.edgeSet → Palette, ProperOn (conflictGraph G) p.E c ∧
      (p.Z c p.a ∩ p.Z c p.b).card ≤ 4-p.rows.card := by
  obtain ⟨c,h⟩ := lift_exterior p.sub_bridge hc (fun x y => x ∈ p.extra p.a ∧ y ∈ p.extra p.b)
    (fun _ _ h => Or.inr (Or.inl h)) p.E p.endpoints
  exact ⟨c,p.of_separated h⟩

lemma color_bound (c : G.edgeSet → Palette) (hx : G.Adj x y)
    (hy : y ∈ p.hubs ∨ y ∈ p.rows) : (p.colors c x).card ≤ 3 := by
  have hmiss : site hx ∉ incident p.E x := by
    intro h
    have hn := p.exterior_free (mem_incident.mp h).1 (Sym2.mem_mk_right _ _)
    exact hy.elim hn.1 hn.2
  have hsub : insert (site hx) (incident p.E x) ⊆ incident univ x := by
    intro e he
    refine mem_incident.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp he with rfl|he
    · exact Sym2.mem_mk_left _ _
    exact (mem_incident.mp he).2
  have hle := (card_le_card hsub).trans ((incident_le _ _).trans (p.four x))
  rw [card_insert_of_notMem hmiss] at hle
  exact card_image_le.trans (by omega)

lemma D_bound (c : G.edgeSet → Palette) (hi : i ∈ p.rows) : (p.D c i).card ≤ 6 := by
  have h := card_biUnion_le_card_mul (p.tips i) (p.colors c) 3
    (fun _ hx => p.color_bound c (p.tip_adj hx).symm (.inr hi))
  rwa [p.tips_card hi] at h

lemma Z_bound (c : G.edgeSet → Palette) (hs : s ∈ p.hubs) :
    (p.Z c s).card ≤ 3*(4-p.rows.card) := by
  have h := card_biUnion_le_card_mul (p.extra s) (p.colors c) 3
    (fun _ hx => p.color_bound c (p.extra_adj hx).symm (.inl hs))
  rwa [p.extra_card hs,mul_comm] at h

lemma C_sub (c : G.edgeSet → Palette) (hi : i ∈ p.rows) : p.C c ⊆ p.D c i := core_subset hi

lemma C_bound (c : G.edgeSet → Palette) : (p.C c).card ≤ 6 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < p.rows.card from lt_of_lt_of_le (by decide) p.wide)
  exact (card_le_card (p.C_sub c hi)).trans (p.D_bound c hi)

end ErdosNesetrilDelta4.Hub.Frame
