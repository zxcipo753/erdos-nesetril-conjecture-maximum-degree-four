module

public import ErdosNesetrilDelta4.HubFrame

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {Q : Finset G.edgeSet} {u v w x y z : V}

def Mark (Q : Finset G.edgeSet) (x y : V) : Prop := ∃ h : G.Adj x y, site h ∈ Q

lemma Mark.adj (h : Mark Q x y) : G.Adj x y := h.choose
lemma Mark.mem (h : Mark Q x y) : site h.adj ∈ Q := h.choose_spec
lemma Mark.rev (h : Mark Q x y) : Mark Q y x :=
  ⟨h.adj.symm,by rw [site_swap]; exact h.mem⟩

lemma Mark.reach (h : (conflictGraph G).IsClique (Q : Set G.edgeSet)) (ha : Mark Q u v)
    (hb : Mark Q x y) :
    u = x ∨ u = y ∨ v = x ∨ v = y ∨ G.Adj u x ∨ G.Adj u y ∨ G.Adj v x ∨ G.Adj v y := by
  by_cases he : site ha.adj = site hb.adj
  · rcases site_eq_iff.mp he with he|he
    · exact .inl he.1
    · exact .inr (.inl he.1)
  obtain ⟨_,a,ha',b,hb',hab⟩ := h ha.mem hb.mem he
  rw [site_mem] at ha' hb'
  grind

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

structure RedStar (G : SimpleGraph V) [DecidableRel G.Adj] where
  U : Finset G.edgeSet
  Q : Finset G.edgeSet
  root : V
  reg : ∀ i, G.degree i = 4
  active : Active G U
  hubs : NoHubs G
  patch : NoPatch G
  sub : Q ⊆ U
  clique : (conflictGraph G).IsClique (Q : Set G.edgeSet)
  maximal : ∀ z, (incident Q z).card ≤ (incident Q root).card
  branch : 2 ≤ (incident Q root).card

namespace RedStar

variable (p : RedStar G) {i j : V}

include p in
lemma four (z : V) : G.degree z ≤ 4 := (p.reg z).le
lemma clean (h : Mark p.Q x y) (hx : G.Adj x z) : ¬G.Adj y z :=
  fun hy => p.active.clean _ (p.sub h.mem) (triangular_iff.mpr ⟨z,hx,hy⟩)

noncomputable def rows := G.neighborFinset p.root
noncomputable def I := p.rows.filter (Mark p.Q p.root)
noncomputable def near := (p.Q \ incident p.Q p.root) ∩ Hub.touch G p.rows
noncomputable def far := (p.Q \ incident p.Q p.root) \ Hub.touch G p.rows

lemma row : i ∈ p.rows ↔ G.Adj p.root i := G.mem_neighborFinset _ _
lemma rows_card : p.rows.card = 4 := by rw [rows,card_neighborFinset_eq_degree,p.reg]
lemma in_I : i ∈ p.I ↔ Mark p.Q p.root i :=
  mem_filter.trans (and_iff_right_of_imp (fun h => p.row.mpr h.adj))
lemma red_card : (incident p.Q p.root).card = p.I.card :=
  Hub.incident_from (filter_subset _ _) fun _ h =>
    ⟨fun he => p.in_I.mpr ⟨h,he⟩,fun hi => (p.in_I.mp hi).mem⟩

lemma two : 2 ≤ p.I.card := p.red_card ▸ p.branch
lemma cap : p.I.card ≤ 4 := by
  rw [← p.red_card]
  exact (incident_le _ _).trans (p.four _)

lemma count : p.Q.card = p.I.card + p.near.card + p.far.card := by
  have hs : incident p.Q p.root ⊆ p.Q := filter_subset _ _
  have h := card_sdiff_add_card_eq_card hs
  have h' := card_sdiff_add_card_inter (p.Q \ incident p.Q p.root) (Hub.touch G p.rows)
  rw [p.red_card] at h
  unfold near far
  omega

lemma two_rows : ∃ i ∈ p.I, ∃ j ∈ p.I, i ≠ j := one_lt_card.mp p.two
lemma row_ne (hi : i ∈ p.rows) : i ≠ p.root := (p.row.mp hi).ne.symm

lemma far_end {e : G.edgeSet} (he : e ∈ p.far) (hx : x ∈ e.val) :
    x ≠ p.root ∧ x ∉ p.rows := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  obtain ⟨he,hv⟩ := mem_sdiff.mp he
  exact ⟨fun h => hv (mem_incident.mpr ⟨he,h ▸ hx⟩),fun h => hn (Hub.mem_touch.mpr ⟨x,h,hx⟩)⟩

lemma far_mark (h : Mark p.far x y) : Mark p.Q x y :=
  ⟨h.adj,(mem_sdiff.mp (mem_sdiff.mp h.mem).1).1⟩

lemma ends_out (h : Mark p.far x y) : x ≠ p.root ∧ x ∉ p.rows :=
  p.far_end h.mem (Sym2.mem_mk_left _ _)

lemma cover (h : Mark p.far x y) (hi : i ∈ p.I) : G.Adj i x ∨ G.Adj i y := by
  have hr := p.in_I.mp hi
  have hreach := Mark.reach p.clique hr (p.far_mark h)
  obtain ⟨hx,hx'⟩ := p.ends_out h
  obtain ⟨hy,hy'⟩ := p.ends_out h.rev
  have hri : G.Adj p.root i := hr.adj
  rw [p.row] at hx' hy'
  rcases hreach with rfl | rfl | rfl | rfl | h1 | h1 | h1 | h1
  · exact (hx rfl).elim
  · exact (hy rfl).elim
  · exact (hx' hri).elim
  · exact (hy' hri).elim
  · exact (hx' h1).elim
  · exact (hy' h1).elim
  · exact .inl h1
  · exact .inr h1

lemma far_split (h : Mark p.far x y) (hi : i ∈ p.I) : G.Adj i x ↔ ¬ G.Adj i y :=
  ⟨fun hx hy => p.clean (p.far_mark h) hx.symm hy.symm,
    fun hy => (p.cover h hi).resolve_right hy⟩

include p in
lemma two_common (hij : i ≠ j) (h₁ : G.Adj i x) (h₂ : G.Adj i y)
    (h₃ : G.Adj j x) (h₄ : G.Adj j y) (hne : x ≠ y) (hz : G.Adj i z)
    (hz' : G.Adj j z) : z = x ∨ z = y := by
  by_contra! hn
  exact Patch.no_third p.hubs hij hne hn.1.symm hn.2.symm h₁ h₂ hz h₃ h₄ hz'

lemma unique_col (hi : i ∈ p.rows) (hj : j ∈ p.rows) (hne : i ≠ j)
    (hx : x ≠ p.root) (hy : y ≠ p.root) (hix : G.Adj i x) (hjx : G.Adj j x)
    (hiy : G.Adj i y) (hjy : G.Adj j y) : x = y :=
  (p.two_common hne (p.row.mp hi).symm hiy (p.row.mp hj).symm hjy hy.symm hix hjx).resolve_left hx

lemma square_of_two (hi : i ∈ p.rows) (hj : j ∈ p.rows) (hij : i ≠ j)
    (hx : x ≠ p.root) (hix : G.Adj i x) (hjx : G.Adj j x) :
    Square G p.root i x j :=
  ⟨p.row.mp hi,hix,hjx.symm,p.row.mp hj |>.symm,hx.symm,hij⟩

lemma near_form {e : G.edgeSet} (he : e ∈ p.near) :
    ∃ i ∈ p.rows, ∃ x, x ≠ p.root ∧ x ∉ p.rows ∧
      ∃ h : Mark p.Q i x, e = site h.adj := by
  obtain ⟨h',ht⟩ := mem_inter.mp he
  obtain ⟨hq,hv⟩ := mem_sdiff.mp h'
  obtain ⟨i,hi,hm⟩ := Hub.mem_touch.mp ht
  obtain ⟨x,h,rfl⟩ := Hub.edge_at hm
  have hn : x ≠ p.root := fun eq => hv (mem_incident.mpr ⟨hq,site_mem.mpr (.inr eq.symm)⟩)
  have hnr : x ∉ p.rows := fun hx =>
    p.active.clean _ (p.sub hq) (triangular_iff.mpr ⟨p.root,(p.row.mp hi).symm,(p.row.mp hx).symm⟩)
  exact ⟨i,hi,x,hn,hnr,⟨h,hq⟩,rfl⟩

lemma near_sub : p.near ⊆ p.Q :=
  fun _ h => (mem_sdiff.mp (mem_inter.mp h).1).1

end RedStar

lemma red_maximum {U : Finset G.edgeSet} (hr : ∀ z, G.degree z = 4) (a : Active G U)
    (hn : NoHubs G) (hp : NoPatch G) (hs : Q ⊆ U)
    (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet)) (h : 7 < Q.card) :
    ∃ p : RedStar G, p.Q = Q ∧ p.U = U := by
  by_cases hm : ∀ x, (incident Q x).card ≤ 1
  · exact (h.not_ge (matching_bound (fun z => (hr z).le) Q hq hm)).elim
  push Not at hm
  obtain ⟨x,hx⟩ := hm
  obtain ⟨v,_,hv⟩ := exists_max_image (univ : Finset V) (fun z => (incident Q z).card)
    ⟨x,mem_univ _⟩
  exact ⟨⟨U,Q,v,hr,a,hn,hp,hs,hq,fun z => hv z (mem_univ _),
    hx.trans_le (hv x (mem_univ _))⟩,rfl,rfl⟩

end ErdosNesetrilDelta4
