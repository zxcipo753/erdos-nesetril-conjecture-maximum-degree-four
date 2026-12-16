module

public import ErdosNesetrilDelta4.Conflict

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

def incident [DecidableEq V] (U : Finset G.edgeSet) (x : V) : Finset G.edgeSet :=
  U.filter fun e => x ∈ e.val

lemma mem_incident [DecidableEq V] {U : Finset G.edgeSet} {x : V} {e : G.edgeSet} :
    e ∈ incident U x ↔ e ∈ U ∧ x ∈ e.val := mem_filter

lemma incident_le [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
    (U : Finset G.edgeSet) (x : V) : (incident U x).card ≤ G.degree x := by
  rw [← G.card_incidenceFinset_eq_degree]
  apply card_le_card_of_injOn Subtype.val
  · intro e he
    exact SimpleGraph.mem_incidenceFinset.mpr ⟨e.property, (mem_incident.mp he).2⟩
  · exact Subtype.val_injective.injOn

variable [Fintype V]

/-- Rim vertices are outside both endpoints. -/
noncomputable def rim (e : G.edgeSet) : Finset V :=
  univ.filter fun x => x ∉ e.val ∧ ∃ y ∈ e.val, G.Adj y x

lemma mem_rim {e : G.edgeSet} {x : V} :
    x ∈ rim e ↔ x ∉ e.val ∧ ∃ y ∈ e.val, G.Adj y x :=
  mem_filter_univ _

lemma rim_of_site [DecidableEq V] [DecidableRel G.Adj] {a b : V} (h : G.Adj a b) :
    rim (site h) = (G.neighborFinset a).erase b ∪ (G.neighborFinset b).erase a := by
  ext x
  rw [mem_rim, mem_union, mem_erase, mem_erase, mem_neighborFinset, mem_neighborFinset]
  simp only [site_mem]
  have ha : G.Adj a x → x ≠ a := fun h' => h'.ne.symm
  have hb : G.Adj b x → x ≠ b := fun h' => h'.ne.symm
  grind

lemma shared_endpoint_rim {e f : G.edgeSet} {x : V} (hne : e ≠ f)
    (he : x ∈ e.val) (hf : x ∈ f.val) : ∃ z ∈ rim e, z ∈ f.val := by
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hf
  have hxz : G.Adj x z := G.mem_edgeSet.mp (hz ▸ f.property)
  have hn : z ∉ e.val := by
    intro h
    exact hne (Subtype.ext (((Sym2.mem_and_mem_iff hxz.ne).mp ⟨he, h⟩).trans hz.symm))
  exact ⟨z, mem_rim.mpr ⟨hn, x, he, hxz⟩, hz.symm ▸ Sym2.mem_mk_right x z⟩

theorem conflict_iff_hits {e f : G.edgeSet} :
    (conflictGraph G).Adj e f ↔ ∃ z ∈ rim e, z ∈ f.val := by
  constructor
  · rintro ⟨hne, x, hx, y, hy, hxy⟩
    by_cases h : y ∈ e.val
    · exact shared_endpoint_rim hne h hy
    have hn : x ≠ y := fun eq => h (eq ▸ hx)
    exact ⟨y, mem_rim.mpr ⟨h, x, hx, hxy.resolve_left hn⟩, hy⟩
  · rintro ⟨z, hz, hf⟩
    obtain ⟨hn, x, hx, h⟩ := mem_rim.mp hz
    exact ⟨fun eq => hn (eq.symm ▸ hf), x, hx, z, hf, .inr h⟩

noncomputable def internalSites (U : Finset G.edgeSet) (R : Finset V) : Finset G.edgeSet :=
  U.filter fun f => ∀ z ∈ f.val, z ∈ R

variable [DecidableEq V]

lemma count_ends (R : Finset V) (f : G.edgeSet) :
    (R.filter fun z => z ∈ f.val).card =
      (if ∃ z ∈ R, z ∈ f.val then 1 else 0) + (if ∀ z ∈ f.val, z ∈ R then 1 else 0) := by
  obtain ⟨x, y, h, rfl⟩ := site_cases f
  have eq : (R.filter fun z => z ∈ (site h).val) = R ∩ {x,y} := by
    ext z
    simp only [mem_filter, site_mem, mem_inter, mem_insert, mem_singleton]
  have hit : (∃ z ∈ R, z ∈ (site h).val) ↔ x ∈ R ∨ y ∈ R := by
    simp only [site_mem]
    grind
  have both : (∀ z ∈ (site h).val, z ∈ R) ↔ x ∈ R ∧ y ∈ R := Sym2.ball
  rw [eq, if_congr hit rfl rfl, if_congr both rfl rfl]
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
  · have hu : R ∩ {x, y} = {x, y} := by ext; simp only [mem_inter, mem_insert, mem_singleton]; grind
    rw [hu, card_pair h.ne, ite_eq_left (Or.inl hx), ite_eq_left ⟨hx, hy⟩]
  · have hu : R ∩ {x, y} = {x} := by ext; simp only [mem_inter, mem_insert, mem_singleton]; grind
    simp [hu, hx, hy]
  · have hu : R ∩ {x, y} = {y} := by ext; simp only [mem_inter, mem_insert, mem_singleton]; grind
    simp [hu, hx, hy]
  · have hu : R ∩ {x, y} = ∅ := by ext; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty]; grind
    simp [hu, hx, hy]

/-- Equation (rim), in additive form so there is no truncated subtraction. -/
theorem rim_identity (e : G.edgeSet) (U : Finset G.edgeSet) :
    (contacts (conflictGraph G) U e).card + (internalSites U (rim e)).card =
      ∑ x ∈ rim e, (incident U x).card := by
  have flip : (∑ x ∈ rim e, (incident U x).card) =
      ∑ f ∈ U, ((rim e).filter fun z => z ∈ f.val).card := by
    simpa only [sum_boole, Nat.cast_id, incident] using
      (sum_comm (s := rim e) (t := U)
        (f := fun x (f : G.edgeSet) => if x ∈ f.val then (1 : ℕ) else 0))
  rw [flip]
  simp_rw [count_ends, ← conflict_iff_hits]
  rw [sum_add_distrib]
  simp only [sum_boole, Nat.cast_id]
  congr 1 <;> (congr 1; ext f; simp [contacts, internalSites])

lemma rim_bound (e : G.edgeSet) (U : Finset G.edgeSet) {r : ℕ}
    (hr : ∀ x ∈ rim e, (incident U x).card ≤ r) :
    (contacts (conflictGraph G) U e).card + (internalSites U (rim e)).card ≤
      (rim e).card * r := by
  rw [rim_identity]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum hr

variable [DecidableRel G.Adj]

lemma rim_side {u v : V} (h : G.Adj u v) :
    ((G.neighborFinset u).erase v).card + 1 = G.degree u := by
  rw [card_erase_add_one ((G.mem_neighborFinset _ _).mpr h), card_neighborFinset_eq_degree]

lemma rim_overlap {u v : V} (h : G.Adj u v) :
    (rim (site h)).card + ((G.neighborFinset u) ∩ (G.neighborFinset v)).card + 2 =
      G.degree u + G.degree v := by
  have he : (G.neighborFinset u).erase v ∩ (G.neighborFinset v).erase u =
      G.neighborFinset u ∩ G.neighborFinset v := by
    ext x
    simp only [mem_inter, mem_erase, mem_neighborFinset]
    exact ⟨fun k => ⟨k.1.2, k.2.2⟩,
      fun k => ⟨⟨k.2.ne.symm, k.1⟩, k.1.ne.symm, k.2⟩⟩
  rw [rim_of_site, ← he, card_union_add_card_inter]
  have ha := rim_side h
  have hb := rim_side h.symm
  omega

lemma rim_size (h : ∀ v, G.degree v ≤ 4) (e : G.edgeSet) : (rim e).card ≤ 6 := by
  obtain ⟨x, y, hxy, rfl⟩ := site_cases e
  have := rim_overlap hxy
  have hx := h x
  have hy := h y
  omega

lemma rim_size_triangle (h : ∀ v, G.degree v ≤ 4) {e : G.edgeSet} (ht : Triangular e) :
    (rim e).card ≤ 5 := by
  obtain ⟨x, y, hxy, rfl⟩ := site_cases e
  obtain ⟨z, hxz, hyz⟩ := triangular_iff.mp ht
  have hp : 0 < (G.neighborFinset x ∩ G.neighborFinset y).card :=
    card_pos.mpr ⟨z, mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hxz, (G.mem_neighborFinset _ _).mpr hyz⟩⟩
  have := rim_overlap hxy
  have hx := h x
  have hy := h y
  omega

lemma rim_degree (h : ∀ v, G.degree v ≤ 4) (e : G.edgeSet) (U : Finset G.edgeSet) :
    (contacts (conflictGraph G) U e).card + (internalSites U (rim e)).card ≤
      (rim e).card * 4 :=
  rim_bound e U fun x _ => (incident_le U x).trans (h x)

theorem conflict_bound (h : ∀ v, G.degree v ≤ 4) (U : Finset G.edgeSet) (e : G.edgeSet) :
    (contacts (conflictGraph G) U e).card ≤ 24 := by
  have := rim_degree h e U
  have := rim_size h e
  omega

theorem triangular_bound (h : ∀ v, G.degree v ≤ 4) (U : Finset G.edgeSet)
    {e : G.edgeSet} (ht : Triangular e) : (contacts (conflictGraph G) U e).card ≤ 20 := by
  have := rim_degree h e U
  have := rim_size_triangle h ht
  omega

end ErdosNesetrilDelta4
