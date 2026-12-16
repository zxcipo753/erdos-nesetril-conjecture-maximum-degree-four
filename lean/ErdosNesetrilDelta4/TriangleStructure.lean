module

public import ErdosNesetrilDelta4.Active

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset G.edgeSet} {v x y w z : V}

lemma Active.triangle_exact (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y) :
    (incident U v).card = 2 := by
  obtain ⟨_,_,he⟩ := a.at_vertex x
  exact (a.triangle_rim h hvx.symm hxy hvy he).2.1

lemma Active.triangle_exit (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y)
    (hvw : G.Adj v w) (hwx : w ≠ x) (hwy : w ≠ y) : site hvw ∈ U := by
  by_contra hn
  have hv := a.triangle_exact h hvx hvy hxy
  have hx : site hvx ∉ insert (site hvw) U := by
    intro h'
    rcases mem_insert.mp h' with he | he
    · exact (site_eq_iff.mp he).elim (fun k => hwx k.2.symm) (fun k => hvw.ne k.1)
    · exact a.clean _ he (triangular_iff.mpr ⟨y,hvy,hxy⟩)
  have hy : site hvy ∉ insert (site hvw) U := by
    intro h'
    rcases mem_insert.mp h' with he | he
    · exact (site_eq_iff.mp he).elim (fun k => hwy k.2.symm) (fun k => hvw.ne k.1)
    · exact a.clean _ he (triangular_iff.mpr ⟨x,hvx,hxy.symm⟩)
  have hne : site hvx ≠ site hvy := fun e =>
    (site_eq_iff.mp e).elim (fun k => hxy.ne k.2) (fun k => hvy.ne k.1)
  have hcard := incident_missing h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) hne hx hy
  have heq : incident (insert (site hvw) U) v = insert (site hvw) (incident U v) := by
    ext e
    simp only [mem_incident,mem_insert]
    have hm : v ∈ (site hvw).val := Sym2.mem_mk_left _ _
    grind
  rw [heq,card_insert_of_notMem (fun k => hn (mem_incident.mp k).1),hv] at hcard
  omega

lemma Active.triangle_unique (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y)
    (hvw : G.Adj v w) (hvz : G.Adj v z) (hwz : G.Adj w z) :
    w = x ∨ w = y := by
  by_contra! hn
  exact a.clean _ (a.triangle_exit h hvx hvy hxy hvw hn.1 hn.2)
    (triangular_iff.mpr ⟨z,hvz,hwz⟩)

lemma Active.beyond_triangle (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y)
    {hvw : G.Adj v w} (he : site hvw ∈ U) (hwz : G.Adj w z) (hne : z ≠ v) :
    (incident U z).card = 4 := by
  have hn : ¬ G.Adj v z :=
    fun k => a.clean _ he (triangular_iff.mpr ⟨z,k,hwz⟩)
  have hr : z ∈ rim (site hvw) :=
    mem_rim.mpr ⟨fun k => (site_mem.mp k).elim hne hwz.ne.symm,
      w,Sym2.mem_mk_right _ _,hwz⟩
  exact (a.triangle_rim h hvx hvy hxy he).2.2.2 z hr
    (fun eq => hn (eq.symm ▸ hvx)) (fun eq => hn (eq.symm ▸ hvy))

lemma Active.no_square_exit (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    {r : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y)
    (sq : Square G v w z r) (he : site sq.uv ∈ U) : False := by
  have full := a.beyond_triangle h hvx hvy hxy he sq.vw sq.uw.symm
  have hop := active_of_full h full (e := site sq.wz) (Sym2.mem_mk_left _ _)
  have hm : site sq.wz ∈ internalSites U (rim (site sq.uv)) := by
    simp only [internalSites, mem_filter]
    exact ⟨hop, opposite_internal (opposite_sites sq)⟩
  rw [(a.triangle_rim h hvx hvy hxy he).1] at hm
  exact notMem_empty _ hm

theorem Active.squares_avoid (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    {r : V} (sq : Square G v w z r) : ¬ TriangularVertex G v := by
  rintro ⟨x,y,hx,hy,hxy⟩
  have hw : w = x ∨ w = y := by
    by_contra! hn
    exact a.no_square_exit h hx hy hxy sq (a.triangle_exit h hx hy hxy sq.uv hn.1 hn.2)
  have hr : r = x ∨ r = y := by
    by_contra! hn
    exact a.no_square_exit h hx hy hxy sq.reverse
      (a.triangle_exit h hx hy hxy sq.zu.symm hn.1 hn.2)
  have hwr : G.Adj w r := by
    have := sq.vz
    have := hxy.symm
    grind
  have he := a.triangle_exit h sq.uv.symm hwr sq.zu.symm sq.vw sq.uw.symm sq.wz.ne
  exact a.clean _ he (triangular_iff.mpr ⟨r,hwr,sq.wz⟩)

lemma Active.full_at_exit (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y)
    {hvw : G.Adj v w} (he : site hvw ∈ U) : (incident U w).card = 4 := by
  have hm : site hvw ∈ incident U v := mem_incident.mpr ⟨he,Sym2.mem_mk_left _ _⟩
  have hpos : 0 < ((incident U v).erase (site hvw)).card := by
    rw [card_erase_of_mem hm,a.triangle_exact h hvx hvy hxy]
    decide
  obtain ⟨f,hf⟩ := card_pos.mp hpos
  obtain ⟨hn,hf⟩ := mem_erase.mp hf
  obtain ⟨hu,hv⟩ := mem_incident.mp hf
  obtain ⟨z,hz⟩ := Sym2.mem_iff_exists.mp hv
  have hvz : G.Adj v z := G.mem_edgeSet.mp (hz ▸ f.property)
  have hsite : f = site hvz := Subtype.ext hz
  rw [hsite] at hn hu
  have hwz : w ≠ z := fun e => hn (site_eq_iff.mpr (.inl ⟨rfl,e.symm⟩))
  have hr : w ∈ rim (site hvz) := mem_rim.mpr
    ⟨fun k => (site_mem.mp k).elim hvw.ne.symm hwz,v,Sym2.mem_mk_left _ _,hvw⟩
  have hnt := a.clean _ he
  have h₁ : w ≠ x := by
    rintro rfl
    exact hnt (triangular_iff.mpr ⟨y,hvy,hxy⟩)
  have h₂ : w ≠ y := by
    rintro rfl
    exact hnt (triangular_iff.mpr ⟨x,hvx,hxy.symm⟩)
  exact (a.triangle_rim h hvx hvy hxy hu).2.2.2 w hr h₁ h₂

theorem Active.triangle_neighbor (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    (hw : ¬ TriangularVertex G w) (hv : TriangularVertex G v) (hv' : TriangularVertex G z)
    (hvw : G.Adj v w) (hwz : G.Adj w z) : v = z := by
  obtain ⟨x,y,hx,hy,hxy⟩ := hv
  have h₁ : w ≠ x := by
    rintro rfl
    exact hw ⟨v,y,hx.symm,hxy,hy⟩
  have h₂ : w ≠ y := by
    rintro rfl
    exact hw ⟨v,x,hy.symm,hxy.symm,hx⟩
  have he := a.triangle_exit h hx hy hxy hvw h₁ h₂
  by_contra hne
  have := a.beyond_triangle h hx hy hxy he hwz (Ne.symm hne)
  have := a.triangle_rank h hv'
  omega

end ErdosNesetrilDelta4
