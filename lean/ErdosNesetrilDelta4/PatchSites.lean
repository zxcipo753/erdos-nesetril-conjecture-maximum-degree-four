module

public import ErdosNesetrilDelta4.PatchFrame

@[expose] public section

namespace ErdosNesetrilDelta4.Patch

open SimpleGraph Finset

def row : Fin 10 → Fin 8 := ![0,0,0,0,1,3,2,3,2,1]
def col : Fin 10 → Fin 8 := ![1,2,3,4,7,5,7,6,5,6]

lemma patch_edges : ∀ i, linked (row i) (col i) := by decide

def cross (i j : Fin 10) : Prop :=
  linked (row i) (row j) ∨ linked (row i) (col j) ∨
  linked (col i) (row j) ∨ linked (col i) (col j)

instance (i j : Fin 10) : Decidable (cross i j) := by
  unfold cross
  infer_instance

def across (i j : Fin 10) : Prop :=
  row i ≠ row j ∧ row i ≠ col j ∧ col i ≠ row j ∧ col i ≠ col j ∧
    ((linked (row i) (row j) ∧ linked (col i) (col j)) ∨
      (linked (row i) (col j) ∧ linked (col i) (row j)))

instance (i j : Fin 10) : Decidable (across i j) := by
  unfold across
  infer_instance

def inPatch (i : Fin 10) : Finset (Fin 10) := univ.filter (fun j => i ≠ j ∧ cross i j)

def squareMates (i : Fin 10) : Finset (Fin 10) := univ.filter (across i)

/-- The two tables involve only ten sites. -/
lemma local_sizes : ∀ i : Fin 10,
    (inPatch i).card = (if i.val < 4 then 9 else 8) ∧
    (squareMates i).card = (if i.val < 3 then 2 else if i.val = 3 then 0 else 1) := by
  decide +kernel

lemma no_reversal : ∀ i j : Fin 10,
    (row i = row j ∧ col i = col j) ∨ (row i = col j ∧ col i = row j) → i = j := by
  decide +kernel

lemma missing_table : ∀ i j : Fin 10, ¬cross i j →
    row i ≠ 4 ∧ col i ≠ 4 ∧ row j ≠ 4 ∧ col j ≠ 4 ∧
    row i ≠ row j ∧ row i ≠ col j ∧ col i ≠ row j ∧ col i ≠ col j := by
  decide +kernel

variable {V : Type*} {G : SimpleGraph V} {p : Fin 8 → V}

/-- The ten sites are indexed in the order of Appendix B. -/
def Frame.e (h : Frame G p) (i : Fin 10) : G.edgeSet :=
  site (h.edges _ _ (patch_edges i))

lemma Frame.injective (h : Frame G p) : Function.Injective h.e := by
  intro i j he
  apply no_reversal
  rcases site_eq_iff.mp he with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨h.inj a,h.inj b⟩
  · exact .inr ⟨h.inj a,h.inj b⟩

lemma Frame.conflict (h : Frame G p) (i j : Fin 10) :
    (conflictGraph G).Adj (h.e i) (h.e j) ↔ i ≠ j ∧ cross i j := by
  have hi := h.injective
  constructor
  · rintro ⟨hne,x,hx,y,hy,hxy⟩
    refine ⟨fun k => hne (congrArg _ k),?_⟩
    by_contra hn
    obtain ⟨ha,hb,hc,hd,h₁,h₂,h₃,h₄⟩ := missing_table i j hn
    unfold cross at hn
    rcases site_mem.mp hx with ex | ex <;> rcases site_mem.mp hy with ey | ey <;>
      rw [ex,ey] at hxy
    · exact hn (.inl (h.exactOnSix _ _ ha hc (hxy.resolve_left (fun e => h₁ (h.inj e)))))
    · exact hn (.inr (.inl (h.exactOnSix _ _ ha hd (hxy.resolve_left (fun e => h₂ (h.inj e))))))
    · exact hn (.inr (.inr (.inl (h.exactOnSix _ _ hb hc (hxy.resolve_left (fun e => h₃ (h.inj e)))))))
    · exact hn (.inr (.inr (.inr (h.exactOnSix _ _ hb hd (hxy.resolve_left (fun e => h₄ (h.inj e)))))))
  · rintro ⟨hne,hh⟩
    refine ⟨fun eq => hne (hi eq),?_⟩
    rcases hh with k | k | k | k
    · exact ⟨_,Sym2.mem_mk_left _ _,_,Sym2.mem_mk_left _ _,.inr (h.edges _ _ k)⟩
    · exact ⟨_,Sym2.mem_mk_left _ _,_,Sym2.mem_mk_right _ _,.inr (h.edges _ _ k)⟩
    · exact ⟨_,Sym2.mem_mk_right _ _,_,Sym2.mem_mk_left _ _,.inr (h.edges _ _ k)⟩
    · exact ⟨_,Sym2.mem_mk_right _ _,_,Sym2.mem_mk_right _ _,.inr (h.edges _ _ k)⟩

lemma Frame.opposite (h : Frame G p) {i j : Fin 10} (ha : across i j) :
    Opposite (h.e i) (h.e j) := by
  obtain ⟨h₁,h₂,h₃,h₄,horiz⟩ := ha
  have hi := h.edges _ _ (patch_edges i)
  have hj := h.edges _ _ (patch_edges j)
  rcases horiz with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact ⟨_,_,_,_,rfl,Sym2.eq_swap,hi,h.edges _ _ hv,hj.symm,(h.edges _ _ hu).symm,
      fun e => h₂ (h.inj e),fun e => h₃ (h.inj e)⟩
  · exact opposite_sites ⟨hi,h.edges _ _ hv,hj,(h.edges _ _ hu).symm,
      fun e => h₁ (h.inj e),fun e => h₄ (h.inj e)⟩

variable [DecidableEq V]

def Frame.sites (h : Frame G p) := univ.image h.e

lemma Frame.card (h : Frame G p) : h.sites.card = 10 := by
  rw [Frame.sites,card_image_of_injective _ h.injective,card_univ,Fintype.card_fin]

lemma Frame.mem (h : Frame G p) (i : Fin 10) : h.e i ∈ h.sites :=
  mem_image_of_mem _ (mem_univ _)

lemma Frame.internal_degree (h : Frame G p) (i : Fin 10) :
    (contacts (conflictGraph G) h.sites (h.e i)).card = (inPatch i).card := by
  have eq : contacts (conflictGraph G) h.sites (h.e i) = (inPatch i).image h.e := by
    ext f
    rw [mem_contacts,Frame.sites,mem_image,mem_image]
    constructor
    · rintro ⟨⟨j,_,rfl⟩,ha⟩
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(h.conflict _ _).mp ha⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,mem_univ _,rfl⟩,(h.conflict _ _).mpr (mem_filter.mp hj).2⟩
  rw [eq,card_image_of_injective _ h.injective]

lemma Frame.list_size [Fintype V] [DecidableRel G.Adj] (h : Frame G p)
    (hg : ∀ v, G.degree v ≤ 4) {S : Finset G.edgeSet} (hd : Disjoint h.sites S)
    (c : G.edgeSet → Palette) (i : Fin 10) :
    (if i.val < 3 then 7 else 5) ≤ (available (conflictGraph G) S c (h.e i)).card := by
  have hs : (squareMates i).image h.e ⊆ oppositeSites (h.e i) := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    simp only [oppositeSites, mem_filter]
    exact ⟨mem_univ _, h.opposite (mem_filter.mp hj).2⟩
  have hsq := card_le_card hs
  rw [card_image_of_injective _ h.injective] at hsq
  have up := squares_bound hg (h.e i)
  have hcon : Disjoint (contacts (conflictGraph G) h.sites (h.e i))
      (contacts (conflictGraph G) S (h.e i)) :=
    Finset.disjoint_left.mpr fun e he1 he2 =>
      Finset.disjoint_left.mp hd (mem_contacts.mp he1).1 (mem_contacts.mp he2).1
  have hle := card_le_card (union_subset
    (contacts_mono (conflictGraph G) (subset_univ h.sites) (h.e i))
    (contacts_mono (conflictGraph G) (subset_univ S) (h.e i)))
  rw [card_union_of_disjoint hcon,h.internal_degree] at hle
  have := available_card (conflictGraph G) S c (h.e i)
  obtain ⟨h₁,h₂⟩ := local_sizes i
  split <;> split at h₁ <;> split at h₂ <;> first | omega | (split at h₂ <;> omega)

end ErdosNesetrilDelta4.Patch
