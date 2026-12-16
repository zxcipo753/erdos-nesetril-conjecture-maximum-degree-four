module

public import ErdosNesetrilDelta4.Rim

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- The four displayed vertices in cyclic order. Diagonals are unrestricted. -/
structure Square (G : SimpleGraph V) (u v w z : V) : Prop where
  uv : G.Adj u v
  vw : G.Adj v w
  wz : G.Adj w z
  zu : G.Adj z u
  uw : u ≠ w
  vz : v ≠ z

variable {u v w z : V}

lemma Square.next (h : Square G u v w z) : Square G v w z u :=
  ⟨h.vw,h.wz,h.zu,h.uv,h.vz,h.uw.symm⟩

lemma Square.reverse (h : Square G u v w z) : Square G u z w v :=
  ⟨h.zu.symm,h.wz.symm,h.vw.symm,h.uv.symm,h.uw,h.vz.symm⟩

def Opposite (e f : G.edgeSet) : Prop :=
  ∃ u v w z, e.val = s(u,v) ∧ f.val = s(w,z) ∧ Square G u v w z

lemma opposite_sites {a : G.Adj u v} {b : G.Adj w z} (h : Square G u v w z) :
    Opposite (site a) (site b) := ⟨u,v,w,z,rfl,rfl,h⟩

/-- The edges opposite a specified site. For a nontriangular site, each
opposite edge determines exactly one square. -/
noncomputable def oppositeSites [Fintype G.edgeSet] (e : G.edgeSet) : Finset G.edgeSet :=
  univ.filter (Opposite e)

lemma square_unique (h : Square G u v w z) (h' : Square G u v z w)
    (hn : ¬ Triangular (site h.uv)) : False :=
  hn (triangular_iff.mpr ⟨w,h'.zu.symm,h.vw⟩)

def TriangularVertex (G : SimpleGraph V) (x : V) : Prop :=
  ∃ a b, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b

def Common (G : SimpleGraph V) (u v w : V) : Prop := G.Adj u w ∧ G.Adj v w

def SquareLink (G : SimpleGraph V) (v i j : V) : Prop :=
  i ≠ j ∧ G.Adj v i ∧ G.Adj v j ∧ ∃ w, w ≠ v ∧ G.Adj i w ∧ G.Adj j w

def squareGraph (G : SimpleGraph V) (v : V) : SimpleGraph (G.neighborSet v) where
  Adj i j := i ≠ j ∧ ∃ w, w ≠ v ∧ G.Adj i w ∧ G.Adj j w
  symm := ⟨by
    rintro i j ⟨hne,w,hw,hi,hj⟩
    exact ⟨hne.symm,w,hw,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma opposite_internal {e f : G.edgeSet} (h : Opposite e f) :
    ∀ z ∈ f.val, z ∈ rim e := by
  obtain ⟨a,b,c,d,he,hf,hs⟩ := h
  intro i hi
  rw [hf,Sym2.mem_iff] at hi
  rw [mem_rim,he]
  rcases hi with rfl | rfl
  · exact ⟨fun k => (Sym2.mem_iff.mp k).elim hs.uw.symm hs.vw.ne.symm,
      b,Sym2.mem_mk_right _ _,hs.vw⟩
  · exact ⟨fun k => (Sym2.mem_iff.mp k).elim hs.zu.ne hs.vz.symm,
      a,Sym2.mem_mk_left _ _,hs.zu.symm⟩

theorem squares_bound (h : ∀ x, G.degree x ≤ 4) (e : G.edgeSet) :
    (contacts (conflictGraph G) univ e).card + (oppositeSites e).card ≤ 24 := by
  have hs : oppositeSites e ⊆ internalSites univ (rim e) := by
    intro f hf
    simp only [internalSites,mem_filter]
    exact ⟨mem_univ _,opposite_internal ((mem_filter.mp hf).2)⟩
  have := card_le_card hs
  have := rim_degree h e univ
  have := rim_size h e
  omega

lemma two_triangle_bound (h : ∀ x, G.degree x ≤ 4)
    (huv : G.Adj u v) (hw : Common G u v w) (hz : Common G u v z)
    (hne : w ≠ z) (U : Finset G.edgeSet) :
    (contacts (conflictGraph G) U (site huv)).card ≤ 16 := by
  have hs (a : V) (ha : Common G u v a) :
      a ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.1,(G.mem_neighborFinset _ _).mpr ha.2⟩
  have hsub := card_le_card (insert_subset (hs w hw) (singleton_subset_iff.mpr (hs z hz)))
  rw [card_pair hne] at hsub
  have := rim_overlap huv
  have := rim_degree h (site huv) U
  have := h u
  have := h v
  omega

lemma matching_bound (h : ∀ x, G.degree x ≤ 4) (Q : Finset G.edgeSet)
    (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet))
    (hm : ∀ x, (incident Q x).card ≤ 1) : Q.card ≤ 7 := by
  rcases Q.eq_empty_or_nonempty with he | ⟨e,he⟩
  · simp [he]
  have hs : Q.erase e ⊆ contacts (conflictGraph G) Q e := by
    intro f hf
    obtain ⟨hne,hf⟩ := mem_erase.mp hf
    exact mem_contacts.mpr ⟨hf,hq he hf hne.symm⟩
  have := card_le_card hs
  have := card_erase_add_one he
  have := rim_bound e Q (fun x _ => hm x)
  have := rim_size h e
  omega

end ErdosNesetrilDelta4
