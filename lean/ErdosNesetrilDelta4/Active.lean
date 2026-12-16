module

public import ErdosNesetrilDelta4.Host
public import ErdosNesetrilDelta4.Criterion

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {U : Finset G.edgeSet} {v w x y : V}

structure Active (G : SimpleGraph V) (U : Finset G.edgeSet) : Prop where
  clean : ∀ e ∈ U, ¬ Triangular e
  high : ∀ e ∈ U, 20 ≤ (contacts (conflictGraph G) U e).card
  meets : ∀ v, ∃ e ∈ U, v ∈ e.val

structure Critical (G : SimpleGraph V) (U : Finset G.edgeSet) : Prop extends Active G U where
  bad : ¬ ∃ c : G.edgeSet → Palette, ProperOn (conflictGraph G) U c
  smaller : ∀ T ⊂ U, ∃ c : G.edgeSet → Palette, ProperOn (conflictGraph G) T c

lemma Active.at_vertex (a : Active G U) (v : V) :
    ∃ (x : V) (h : G.Adj v x), site h ∈ U := by
  obtain ⟨e,he,hm⟩ := a.meets v
  obtain ⟨x,hx⟩ := Sym2.mem_iff_exists.mp hm
  have h : G.Adj v x := G.mem_edgeSet.mp (hx ▸ e.property)
  exact ⟨x,h,(show e = site h from Subtype.ext hx) ▸ he⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma MinimalHost.critical (m : MinimalHost G) : ∃ U, Critical G U := by
  let S := (univ : Finset G.edgeSet).filter fun e => ¬ Triangular e
  have hbad : ¬∃ c : G.edgeSet → Palette, ProperOn (conflictGraph G) S c := by
    rintro ⟨c,hc⟩
    let f : ((conflictGraph G).induce (nonTriangularSites G)).Coloring Palette :=
      Coloring.mk (fun z => c z.val) fun {i j} ha =>
        hc (mem_filter.mpr ⟨mem_univ _,i.property⟩) (mem_filter.mpr ⟨mem_univ _,j.property⟩) ha
    exact m.bad ⟨(extend_nontriangular m.four f).choose⟩
  obtain ⟨T,hs,hbad',hmin,hd⟩ := minimal_core _ _ hbad
  refine ⟨T,⟨fun e he => (mem_filter.mp (hs he)).2,hd,?_⟩,hbad',hmin⟩
  intro v
  by_contra! hn
  let R := (univ : Finset V).erase v
  have hlt : R.card < Fintype.card V := card_erase_lt_of_mem (mem_univ _)
  have h := m.delete _ hlt
  apply hbad'
  apply induced_exterior (le_refl _) h
  intro e he z hz
  exact mem_erase.mpr ⟨fun eq => hn e he (eq ▸ hz),mem_univ _⟩

lemma Active.degree_sum (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    {hv : G.Adj v w} (he : site hv ∈ U) : 7 ≤ G.degree v + G.degree w := by
  have := a.high _ he
  have := rim_degree h (site hv) U
  have := rim_overlap hv
  omega

lemma Active.min_degree (a : Active G U) (h : ∀ i, G.degree i ≤ 4) (v : V) : 3 ≤ G.degree v := by
  obtain ⟨w,_,he⟩ := a.at_vertex v
  have := a.degree_sum h he
  have := h w
  omega

omit [DecidableRel G.Adj] in
lemma saturate_rim {e : G.edgeSet} (lo : ℕ) (hd : lo ≤ (contacts (conflictGraph G) U e).card)
    (f : V → ℕ) (hf : ∀ i ∈ rim e, (incident U i).card ≤ f i)
    (hcap : ∑ i ∈ rim e, f i ≤ lo) :
    (contacts (conflictGraph G) U e).card = lo ∧ internalSites U (rim e) = ∅ ∧
      ∀ i ∈ rim e, (incident U i).card = f i := by
  have h1 := sum_le_sum hf
  have h2 := rim_identity e U
  exact ⟨by omega,card_eq_zero.mp (by omega),(sum_eq_sum_iff_of_le hf).mp (by omega)⟩

lemma Active.low_neighbors (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    (hv : G.degree v = 3) (hvw : G.Adj v w) : G.degree w = 4 := by
  obtain ⟨x,hx,he⟩ := a.at_vertex v
  have := a.degree_sum h he
  have h₁ := h x
  by_cases eq : w = x
  · rw [eq]
    omega
  have hr : w ∈ rim (site hx) :=
    mem_rim.mpr ⟨fun hm => (site_mem.mp hm).elim hvw.ne.symm eq,
      v,Sym2.mem_mk_left _ _,hvw⟩
  have hcap : ∑ _ ∈ rim (site hx), 4 ≤ (20 : ℕ) := by
    rw [sum_const,smul_eq_mul]
    have := rim_overlap hx
    omega
  have hi := (saturate_rim 20 (a.high _ he) (fun _ => 4)
    (fun i _ => (incident_le _ _).trans (h i)) hcap).2.2 w hr
  have hw := incident_le U w
  have := h w
  omega

lemma MinimalHost.regular (m : MinimalHost G) (a : Active G U) (v : V) : G.degree v = 4 := by
  have h := a.min_degree m.four v
  have h' := m.four v
  by_contra he
  have hv : G.degree v = 3 := by omega
  obtain ⟨w,hw,ho⟩ := G.exists_ne_odd_degree_of_exists_odd_degree v (by rw [hv]; decide)
  have := m.four w
  rw [Nat.odd_iff] at ho
  have had := m.low_adjacent hw.symm hv.le (by omega)
  have := a.low_neighbors m.four hv had
  omega

lemma active_of_full (h : ∀ i, G.degree i ≤ 4)
    (hv : (incident U v).card = 4) {e : G.edgeSet} (he : v ∈ e.val) : e ∈ U := by
  by_contra hn
  have hsub : insert e (incident U v) ⊆ incident (insert e U) v := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact mem_incident.mpr ⟨mem_insert_self _ _,he⟩
    obtain ⟨hf,hm⟩ := mem_incident.mp hf
    exact mem_incident.mpr ⟨mem_insert_of_mem hf,hm⟩
  have hle := (card_le_card hsub).trans ((incident_le _ _).trans (h v))
  rw [card_insert_of_notMem (fun hh => hn (mem_incident.mp hh).1),hv] at hle
  omega

lemma Active.triangle_rank (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    (ht : TriangularVertex G v) : (incident U v).card ≤ 2 := by
  obtain ⟨x,y,hx,hy,hxy⟩ := ht
  have hx' : site hx ∉ U := fun k => a.clean _ k (triangular_iff.mpr ⟨y,hy,hxy⟩)
  have hy' : site hy ∉ U := fun k => a.clean _ k (triangular_iff.mpr ⟨x,hx,hxy.symm⟩)
  have hne : site hx ≠ site hy := fun eq =>
    (site_eq_iff.mp eq).elim (fun hh => hxy.ne hh.2) (fun hh => hy.ne hh.1)
  exact incident_missing h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) hne hx' hy'

lemma Active.triangle_rim (a : Active G U) (h : ∀ i, G.degree i ≤ 4)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y)
    {hvw : G.Adj v w} (he : site hvw ∈ U) :
    internalSites U (rim (site hvw)) = ∅ ∧ (incident U x).card = 2 ∧
      (incident U y).card = 2 ∧
      ∀ z ∈ rim (site hvw), z ≠ x → z ≠ y → (incident U z).card = 4 := by
  have hxw : x ≠ w := by
    rintro rfl
    exact a.clean _ he (triangular_iff.mpr ⟨y,hvy,hxy⟩)
  have hyw : y ≠ w := by
    rintro rfl
    exact a.clean _ he (triangular_iff.mpr ⟨x,hvx,hxy.symm⟩)
  have hx : x ∈ rim (site hvw) :=
    mem_rim.mpr ⟨fun k => (site_mem.mp k).elim hvx.ne.symm hxw,v,Sym2.mem_mk_left _ _,hvx⟩
  have hy : y ∈ rim (site hvw) :=
    mem_rim.mpr ⟨fun k => (site_mem.mp k).elim hvy.ne.symm hyw,v,Sym2.mem_mk_left _ _,hvy⟩
  let f := fun z => if z = x ∨ z = y then 2 else 4
  have h₁ (z : V) (_hz : z ∈ rim (site hvw)) : (incident U z).card ≤ f z := by
    unfold f
    split
    · rename_i e
      apply a.triangle_rank h
      rcases e with rfl | rfl
      · exact ⟨v,y,hvx.symm,hxy,hvy⟩
      · exact ⟨v,x,hvy.symm,hxy.symm,hvx⟩
    · exact (incident_le U _).trans (h _)
  have h₂ : ∑ z ∈ rim (site hvw), f z ≤ 20 := by
    let R := rim (site hvw)
    have hym : y ∈ R.erase x := mem_erase.mpr ⟨hxy.ne.symm,hy⟩
    have hle := rim_size h (site hvw)
    have heq : (∑ z ∈ (R.erase x).erase y, f z) = ((R.erase x).erase y).card * 4 := by
      apply sum_const_nat
      intro z hz
      have hz' := (mem_erase.mp hz).1
      have hz'' := (mem_erase.mp (mem_erase.mp hz).2).1
      exact ite_eq_right (not_or.mpr ⟨hz'',hz'⟩)
    change ∑ z ∈ R, f z ≤ 20
    have hx' : x ∈ R := hx
    rw [← add_sum_erase R f hx', ← add_sum_erase _ f hym, heq,
      show f x = 2 by simp [f], show f y = 2 by simp [f]]
    have h1 := card_erase_add_one hym
    have h2 := card_erase_add_one hx'
    change R.card ≤ 6 at hle
    omega
  obtain ⟨_,hno,heq⟩ := saturate_rim 20 (a.high _ he) f h₁ h₂
  refine ⟨hno,by simpa [f] using heq x hx,by simpa [f] using heq y hy,?_⟩
  intro z hz hx' hy'
  exact (heq z hz).trans (ite_eq_right (not_or.mpr ⟨hx',hy'⟩))

end ErdosNesetrilDelta4
