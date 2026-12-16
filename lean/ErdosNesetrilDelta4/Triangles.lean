module

public import ErdosNesetrilDelta4.TriangleBoundary

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Restore any set containing all nontriangular sites, with their colors prescribed.
Removing a full triangle from the target leaves those prescriptions intact.
At an incomplete triangle a missing neighbor supplies the slack for one greedy step. -/
theorem triangle_recursion (h : ∀ v, G.degree v ≤ 4)
    (c : ((conflictGraph G).induce (nonTriangularSites G)).Coloring Palette)
    (U : Finset G.edgeSet) :
    ∃ d : G.edgeSet → Palette, ProperOn (conflictGraph G) U d ∧
      ∀ e : nonTriangularSites G, e.val ∈ U → d e.val = c e := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hall : ∀ e ∈ U, e ∈ nonTriangularSites G
    · let d := fun e : G.edgeSet => if he : e ∈ nonTriangularSites G then c ⟨e,he⟩ else 0
      have hd (e : nonTriangularSites G) : d e.val = c e := dite_eq_left e.property
      refine ⟨d, ?_, fun e _ => hd e⟩
      intro x hx y hy ha
      rw [hd ⟨x,hall x hx⟩, hd ⟨y,hall y hy⟩]
      exact c.valid ha
    push Not at hall
    obtain ⟨e,he,hnot⟩ := hall
    have ht : Triangular e := by
      by_contra hn
      exact hnot hn
    obtain ⟨x,y,hxy,rfl⟩ := site_cases e
    obtain ⟨z,hxz,hyz⟩ := triangular_iff.mp ht
    let T : Finset G.edgeSet := {site hxy,site hxz,site hyz}
    have hT : site hxy ∈ T := mem_insert_self _ _
    by_cases hs : T ⊆ U
    · obtain ⟨d,hd,hc⟩ := ih (U \ T) (sdiff_ssubset hs ⟨_,hT⟩)
      obtain ⟨d',hd',hag⟩ := restore_triangle h hxy hxz hyz hd disjoint_sdiff
      rw [sdiff_union_of_subset hs] at hd'
      refine ⟨d',hd',?_⟩
      intro f hf
      have hn : f.val ∉ T := by
        intro hmem
        apply f.property
        simp only [T,mem_insert,mem_singleton] at hmem
        rcases hmem with hh | hh | hh
        · rw [hh]
          exact ht
        · rw [hh]
          exact triangular_iff.mpr ⟨y,hxy,hyz.symm⟩
        · rw [hh]
          exact triangular_iff.mpr ⟨x,hxy.symm,hxz.symm⟩
      have hf' := mem_sdiff.mpr ⟨hf,hn⟩
      exact (hag f.val hf').trans (hc f hf')
    · obtain ⟨f,hf,hfu⟩ := Finset.not_subset.mp hs
      have ha : (conflictGraph G).Adj (site hxy) f := by
        have hne : site hxy ≠ f := fun eq => hfu (eq ▸ he)
        simp only [T,mem_insert,mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact conflict_of_incident hne (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        · exact conflict_of_incident hne (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      let B := U.erase (site hxy)
      obtain ⟨d,hd,hc⟩ := ih B (erase_ssubset he)
      have hdeg : (contacts (conflictGraph G) B (site hxy)).card < 20 := by
        have hsub : contacts (conflictGraph G) B (site hxy) ⊂
            contacts (conflictGraph G) univ (site hxy) := by
          refine (ssubset_iff_of_subset (contacts_mono _ (subset_univ B) _)).mpr ?_
          exact ⟨f,mem_contacts.mpr ⟨mem_univ _,ha⟩,
            fun h' => hfu (erase_subset _ _ (mem_contacts.mp h').1)⟩
        exact (card_lt_card hsub).trans_le (triangular_bound h _ ht)
      obtain ⟨d',hd',hag⟩ := hd.greedy (notMem_erase _ _) hdeg
      unfold B at hd'
      rw [insert_erase he] at hd'
      refine ⟨d',hd',?_⟩
      intro g hg
      have hne : g.val ≠ site hxy := fun eq => hnot (eq ▸ g.property)
      have hg' : g.val ∈ B := mem_erase.mpr ⟨hne,hg⟩
      exact (hag _ hg').trans (hc g hg')

theorem extend_nontriangular (h : ∀ v, G.degree v ≤ 4)
    (c : ((conflictGraph G).induce (nonTriangularSites G)).Coloring Palette) :
    ∃ d : (conflictGraph G).Coloring Palette, ∀ e : nonTriangularSites G, d e.val = c e := by
  obtain ⟨d,hd,hc⟩ := triangle_recursion h c univ
  obtain ⟨f,hf⟩ := hd.coloring
  exact ⟨f, fun e => (hf e.val).trans (hc e (mem_univ _))⟩

end ErdosNesetrilDelta4
