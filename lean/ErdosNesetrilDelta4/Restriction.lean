module

public import ErdosNesetrilDelta4.SquareCounts

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix

open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} (f : W ↪ V)

def embedSite (G : SimpleGraph V) (e : (G.comap f).edgeSet) : G.edgeSet :=
  ⟨Sym2.map f e.val,by
    obtain ⟨a,b,h,rfl⟩ := site_cases e
    exact G.mem_edgeSet.mpr h⟩

lemma embed_inj (G : SimpleGraph V) : Function.Injective (embedSite f G) := by
  intro e g he
  obtain ⟨a,b,h,rfl⟩ := site_cases e
  obtain ⟨x,y,h',rfl⟩ := site_cases g
  have he' : s(f a,f b) = s(f x,f y) := congrArg Subtype.val he
  rw [site_eq_iff]
  simpa only [Sym2.eq_iff,f.injective.eq_iff] using he'

lemma reflect_conflict {e g : (G.comap f).edgeSet}
    (h : (conflictGraph G).Adj (embedSite f G e) (embedSite f G g)) :
    (conflictGraph (G.comap f)).Adj e g := by
  obtain ⟨hne,a,ha,b,hb,hab⟩ := h
  obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := Sym2.mem_map.mp hb
  exact ⟨fun h' => hne (congrArg _ h'),x,hx,y,hy,hab.imp_left fun h => f.injective h⟩

lemma embed_triangle {e : (G.comap f).edgeSet} (ht : Triangular e) :
    Triangular (embedSite f G e) := by
  obtain ⟨z,hz⟩ := ht
  refine ⟨f z,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Sym2.mem_map.mp hx
  exact hz y hy

lemma embed_opposite {e g : (G.comap f).edgeSet} (ho : Opposite e g) :
    Opposite (embedSite f G e) (embedSite f G g) := by
  obtain ⟨a,b,x,y,he,hg,hs⟩ := ho
  exact ⟨f a,f b,f x,f y,congrArg (Sym2.map f) he,congrArg (Sym2.map f) hg,
    hs.uv,hs.vw,hs.wz,hs.zu,f.injective.ne hs.uw,f.injective.ne hs.vz⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype W] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
lemma restrict_degree (h : ∀ v, G.degree v ≤ 4) (x : W) : (G.comap f).degree x ≤ 4 := by
  refine le_trans ?_ (h (f x))
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn f
  · intro y hy
    exact (G.mem_neighborFinset _ _).mpr (((G.comap f).mem_neighborFinset _ _).mp hy)
  exact f.injective.injOn

lemma restrict_hubs (hn : NoHubs G) : NoHubs (G.comap f) := by
  intro x y hxy
  refine le_trans ?_ (hn _ _ (f.injective.ne hxy))
  apply card_le_card_of_injOn f
  · intro z hz
    simp only [mem_coe,mem_inter,mem_neighborFinset] at hz ⊢
    exact hz
  exact f.injective.injOn

omit [DecidableEq V] [DecidableEq W] in
lemma opp_mono (e : (G.comap f).edgeSet) :
    (oppositeSites e).card ≤ (oppositeSites (embedSite f G e)).card := by
  apply card_le_card_of_injOn (embedSite f G)
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _,embed_opposite f (mem_filter.mp h).2⟩
  exact (embed_inj f G).injOn

omit [DecidableEq W] in
lemma score_mono (R : Finset (G.comap f).edgeSet) :
    score (R.image (embedSite f G)) ≤ score R := by
  unfold score
  rw [sum_image (embed_inj f G).injOn]
  apply sum_le_sum
  intro e _
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add le_rfl (by exact_mod_cast opp_mono f e)

end ErdosNesetrilDelta4.Appendix
