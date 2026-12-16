module

public import ErdosNesetrilDelta4.PatchFrame
public import ErdosNesetrilDelta4.Reuse

@[expose] public section

namespace ErdosNesetrilDelta4.Hub

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

lemma edge_at {e : G.edgeSet} {x : V} (hx : x ∈ e.val) :
    ∃ y, ∃ h : G.Adj x y, e = site h := by
  obtain ⟨y,he⟩ := Sym2.mem_iff_exists.mp hx
  exact ⟨y,G.mem_edgeSet.mp (he ▸ e.property),Subtype.ext he⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def touch (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    Finset G.edgeSet := B.biUnion (incident univ)

lemma mem_touch {B : Finset V} {e : G.edgeSet} :
    e ∈ touch G B ↔ ∃ x ∈ B, x ∈ e.val := by
  simp only [touch,mem_biUnion,mem_incident,mem_univ,true_and]

lemma site_touch {B : Finset V} {i j : V} {h : G.Adj i j} :
    site h ∈ touch G B ↔ i ∈ B ∨ j ∈ B := by
  simp only [mem_touch,site_mem]
  grind

lemma touch_card (B : Finset V) (F : Finset G.edgeSet)
    (hind : ∀ i ∈ B, ∀ j ∈ B, ¬G.Adj i j) (n : ℕ)
    (hc : ∀ i ∈ B, (incident F i).card = n) (hs : F ⊆ touch G B) :
    F.card = B.card*n := by
  have heq : F = B.biUnion (incident F) := by
    ext e
    rw [mem_biUnion]
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := mem_touch.mp (hs h)
      exact ⟨x,hx,mem_incident.mpr ⟨h,he⟩⟩
    · rintro ⟨_,_,h⟩
      exact (mem_incident.mp h).1
  have hd : (B : Set V).PairwiseDisjoint (incident F) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    have h := (Sym2.mem_and_mem_iff hne).mp
      ⟨(mem_incident.mp he).2,(mem_incident.mp he').2⟩
    exact hind i hi j hj (G.mem_edgeSet.mp (h ▸ e.property))
  calc
    F.card = (B.biUnion (incident F)).card := congrArg Finset.card heq
    _ = ∑ i ∈ B, (incident F i).card := card_biUnion hd
    _ = ∑ _ ∈ B, n := sum_congr rfl hc
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma incident_from {F : Finset G.edgeSet} {i : V} {T : Finset V}
    (hs : T ⊆ G.neighborFinset i)
    (h : ∀ j, ∀ h' : G.Adj i j, site h' ∈ F ↔ j ∈ T) :
    (incident F i).card = T.card := by
  have adj (j : V) (hj : j ∈ T) : G.Adj i j := (G.mem_neighborFinset _ _).mp (hs hj)
  symm
  apply card_bij (fun j hj => site (adj j hj))
  · intro j hj
    exact mem_incident.mpr ⟨(h _ _).mpr hj,Sym2.mem_mk_left _ _⟩
  · intro j hj k hk heq
    rcases site_eq_iff.mp heq with heq|heq
    · exact heq.2
    · exact ((adj j hj).ne heq.2.symm).elim
  · intro e he
    obtain ⟨he,hi⟩ := mem_incident.mp he
    obtain ⟨j,hj,rfl⟩ := edge_at hi
    exact ⟨j,(h _ hj).mp he,rfl⟩

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] where
  a : V
  b : V
  ne : a ≠ b
  reg : ∀ v, G.degree v = 4
  U : Finset G.edgeSet
  act : Active G U
  many : 3 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card
  least : ∀ i j : V, i ≠ j → 3 ≤ (G.neighborFinset i ∩ G.neighborFinset j).card →
    (G.neighborFinset a ∩ G.neighborFinset b).card ≤
      (G.neighborFinset i ∩ G.neighborFinset j).card

namespace Frame

variable (p : Frame G) {i j s x : V}

def hubs : Finset V := {p.a,p.b}
def rows : Finset V := G.neighborFinset p.a ∩ G.neighborFinset p.b
def extra (s : V) : Finset V := G.neighborFinset s \ p.rows
def tips (i : V) : Finset V := G.neighborFinset i \ p.hubs
def H := touch G p.hubs
def R := touch G p.rows
def M := p.R \ p.H
def F := p.H \ p.R
def E := (univ : Finset G.edgeSet) \ (p.H ∪ p.R)
def T := p.rows.biUnion p.tips

include p in
lemma four (z : V) : G.degree z ≤ 4 := (p.reg z).le
lemma a_mem : p.a ∈ p.hubs := mem_insert_self _ _
lemma b_mem : p.b ∈ p.hubs := mem_insert_of_mem (mem_singleton_self _)
lemma two : p.hubs.card = 2 := card_pair p.ne
lemma wide : 3 ≤ p.rows.card := p.many

lemma row_iff : i ∈ p.rows ↔ G.Adj p.a i ∧ G.Adj p.b i := by
  rw [rows,mem_inter,mem_neighborFinset,mem_neighborFinset]

lemma link (hs : s ∈ p.hubs) (hi : i ∈ p.rows) : G.Adj s i := by
  rcases mem_insert.mp hs with rfl|hb
  · exact (p.row_iff.mp hi).1
  rw [mem_singleton.mp hb]
  exact (p.row_iff.mp hi).2

lemma disj (hi : i ∈ p.rows) : i ∉ p.hubs := fun h => G.irrefl (p.link h hi)

lemma rows_sub (hs : s ∈ p.hubs) : p.rows ⊆ G.neighborFinset s :=
  fun _ hi => (G.mem_neighborFinset _ _).mpr (p.link hs hi)

lemma k : p.rows.card = 3 ∨ p.rows.card = 4 := by
  have h := card_le_card (p.rows_sub p.a_mem)
  rw [card_neighborFinset_eq_degree,p.reg] at h
  have := p.wide
  omega

lemma square (hi : i ∈ p.rows) : ∃ j, Square G p.a i p.b j := by
  obtain ⟨j,hj,hne⟩ := exists_mem_ne (show 1 < p.rows.card from lt_of_lt_of_le (by decide) p.wide) i
  exact ⟨j,p.link p.a_mem hi,(p.link p.b_mem hi).symm,p.link p.b_mem hj,
    (p.link p.a_mem hj).symm,p.ne,hne.symm⟩

lemma hub_clean (hs : s ∈ p.hubs) : ¬TriangularVertex G s := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < p.rows.card from lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨j,hj⟩ := p.square hi
  rcases mem_insert.mp hs with rfl|hb
  · exact p.act.squares_avoid p.four hj
  rw [mem_singleton.mp hb]
  exact p.act.squares_avoid p.four hj.next.next

lemma row_clean (hi : i ∈ p.rows) : ¬TriangularVertex G i := by
  obtain ⟨j,hj⟩ := p.square hi
  exact p.act.squares_avoid p.four hj.next

lemma hub_ind : ∀ s ∈ p.hubs, ∀ t ∈ p.hubs, ¬G.Adj s t := by
  intro s hs t ht
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < p.rows.card from lt_of_lt_of_le (by decide) p.wide)
  exact no_triangle_edge (p.row_clean hi) (p.link hs hi).symm (p.link ht hi).symm

lemma row_ind : ∀ i ∈ p.rows, ∀ j ∈ p.rows, ¬G.Adj i j :=
  fun _ hi _ hj => no_triangle_edge (p.hub_clean p.a_mem) (p.link p.a_mem hi) (p.link p.a_mem hj)

lemma extra_card (hs : s ∈ p.hubs) : (p.extra s).card = 4 - p.rows.card := by
  rw [extra,card_sdiff_of_subset (p.rows_sub hs),card_neighborFinset_eq_degree,p.reg]

lemma tips_card (hi : i ∈ p.rows) : (p.tips i).card = 2 := by
  have hh : p.hubs ⊆ G.neighborFinset i :=
    fun _ hs => (G.mem_neighborFinset _ _).mpr (p.link hs hi).symm
  rw [tips,card_sdiff_of_subset hh,card_neighborFinset_eq_degree,p.reg,p.two]

lemma tip_adj (hx : x ∈ p.tips i) : G.Adj i x :=
  (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1

lemma tip_free (hi : i ∈ p.rows) (hx : x ∈ p.tips i) : x ∉ p.rows :=
  fun h => p.row_ind _ hi _ h (p.tip_adj hx)

lemma extra_adj (hx : x ∈ p.extra s) : G.Adj s x :=
  (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1

lemma spoke {e : G.edgeSet} (he : e ∈ p.M) :
    ∃ i ∈ p.rows, ∃ x ∈ p.tips i, ∃ h : G.Adj i x, e = site h := by
  obtain ⟨hr,hn⟩ := mem_sdiff.mp he
  obtain ⟨i,hi,hie⟩ := mem_touch.mp hr
  obtain ⟨x,hx,rfl⟩ := edge_at hie
  exact ⟨i,hi,x,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hx,
    fun h => hn (site_touch.mpr (.inr h))⟩,hx,rfl⟩

lemma spoke_mem (hi : i ∈ p.rows) (hx : x ∈ p.tips i) : site (p.tip_adj hx) ∈ p.M := by
  refine mem_sdiff.mpr ⟨site_touch.mpr (.inl hi),?_⟩
  exact fun h => (site_touch.mp h).elim (p.disj hi) (mem_sdiff.mp hx).2

lemma H_card : p.H.card = 8 := by
  refine (touch_card p.hubs p.H p.hub_ind 4 ?_ Subset.rfl).trans (by rw [p.two])
  intro i hi
  rw [← p.reg i,← G.card_neighborFinset_eq_degree]
  exact incident_from Subset.rfl fun j h => iff_of_true (site_touch.mpr (.inl hi))
    ((G.mem_neighborFinset _ _).mpr h)

lemma M_card : p.M.card = 2*p.rows.card := by
  refine (touch_card p.rows p.M p.row_ind 2 ?_ sdiff_subset).trans (Nat.mul_comm _ _)
  intro i hi
  rw [← p.tips_card hi]
  apply incident_from sdiff_subset
  intro x h
  simp only [M,R,H,mem_sdiff,site_touch,mem_neighborFinset,hi,p.disj hi,h]
  tauto

lemma F_card : p.F.card = 2*(4-p.rows.card) := by
  refine (touch_card p.hubs p.F p.hub_ind (4-p.rows.card) ?_ sdiff_subset).trans
    (by rw [p.two])
  intro s hs
  rw [← p.extra_card hs]
  apply incident_from sdiff_subset
  intro x h
  have hn : s ∉ p.rows := fun hi => p.disj hi hs
  simp only [F,R,H,mem_sdiff,site_touch,mem_neighborFinset,hs,hn,h]
  tauto

lemma exterior_free {e : G.edgeSet} (he : e ∈ p.E) (hx : x ∈ e.val) :
    x ∉ p.hubs ∧ x ∉ p.rows := by
  have hn := (mem_sdiff.mp he).2
  exact ⟨fun h => hn (mem_union_left _ (mem_touch.mpr ⟨x,h,hx⟩)),
    fun h => hn (mem_union_right _ (mem_touch.mpr ⟨x,h,hx⟩))⟩

end Frame
end ErdosNesetrilDelta4.Hub
