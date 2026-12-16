module

public import ErdosNesetrilDelta4.Tables

@[expose] public section

namespace ErdosNesetrilDelta4.Construct

open Finset SimpleGraph

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {S : Finset V}
  {F : SimpleGraph (S : Set V)} [DecidableRel F.Adj]

/-- Read the child table at the unique surviving copy of the original site.
Return color zero if the site was removed. -/
def readBack (G : SimpleGraph V) (d : F.edgeSet → Palette) (e : G.edgeSet) : Palette :=
  let R := (univ.filter fun a : F.edgeSet => Sym2.map Subtype.val a.val = e.val).image d
  if h : R.Nonempty then R.min' h else 0

lemma readBack_eq (d : F.edgeSet → Palette) (e : G.edgeSet) (f : F.edgeSet)
    (he : Sym2.map Subtype.val f.val = e.val) : readBack G d e = d f := by
  let R := (univ.filter fun a : F.edgeSet => Sym2.map Subtype.val a.val = e.val).image d
  have h : R.Nonempty := ⟨d f,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
  change (if k : R.Nonempty then R.min' k else 0) = d f
  rw [dite_eq_left h]
  obtain ⟨g,hg,eq⟩ := mem_image.mp (min'_mem R h)
  have heq : g = f := Subtype.ext
    (Sym2.map.injective Subtype.val_injective ((mem_filter.mp hg).2.trans he.symm))
  exact eq.symm.trans (congrArg d heq)

omit [LinearOrder V] [DecidableRel F.Adj] in
lemma survive (hs : G.induce (S : Set V) ≤ F) {e : G.edgeSet}
    (he : ∀ x ∈ e.val, x ∈ S) : ∃ f : F.edgeSet, Sym2.map Subtype.val f.val = e.val := by
  obtain ⟨x,y,hxy,rfl⟩ := site_cases e
  let a : (S : Set V) := ⟨x,he _ (Sym2.mem_mk_left _ _)⟩
  let b : (S : Set V) := ⟨y,he _ (Sym2.mem_mk_right _ _)⟩
  have ha : F.Adj a b := hs (show (G.induce (S : Set V)).Adj a b from hxy)
  exact ⟨site ha,rfl⟩

lemma readBack_ne (hs : G.induce (S : Set V) ≤ F)
    (d : Answer F univ) (e g : G.edgeSet) (he : ∀ x ∈ e.val, x ∈ S)
    (hg : ∀ x ∈ g.val, x ∈ S) (hn : e ≠ g)
    (x : V) (hx : x ∈ e.val) (y : V) (hy : y ∈ g.val)
    (ha : x = y ∨ F.Adj ⟨x,he _ hx⟩ ⟨y,hg _ hy⟩) :
    readBack G d.val e ≠ readBack G d.val g := by
  obtain ⟨e',he'⟩ := survive hs he
  obtain ⟨g',hg'⟩ := survive hs hg
  rw [readBack_eq _ _ _ he',readBack_eq _ _ _ hg']
  apply d.property (mem_univ _) (mem_univ _)
  have hne : e' ≠ g' := by
    rintro rfl
    exact hn (Subtype.ext (he'.symm.trans hg'))
  have lift (v : V) (w : v ∈ S) (z : F.edgeSet) (hz : v ∈ Sym2.map Subtype.val z.val) :
      (⟨v,w⟩ : (S : Set V)) ∈ z.val := by
    obtain ⟨a,ha,hval⟩ := Sym2.mem_map.mp hz
    exact (show a = ⟨v,w⟩ from Subtype.ext hval) ▸ ha
  exact ⟨hne,_,lift _ (he _ hx) e' (he'.symm ▸ hx),_,
    lift _ (hg _ hy) g' (hg'.symm ▸ hy),ha.imp_left Subtype.ext⟩

def retained (hs : G.induce (S : Set V) ≤ F) (U : Finset G.edgeSet)
    (hu : ∀ e ∈ U, ∀ x ∈ e.val, x ∈ S) (d : Answer F univ) : Answer G U :=
  ⟨readBack G d.val,by
    rintro e he g hg ⟨hne,x,hx,y,hy,ha⟩
    exact readBack_ne hs d e g (hu _ he) (hu _ hg) hne x hx y hy
      (ha.imp_right (fun h => hs (show (G.induce (S : Set V)).Adj
        ⟨x,hu _ he _ hx⟩ ⟨y,hu _ hg _ hy⟩ from h)))⟩

variable [Fintype V] [DecidableRel G.Adj]

def hubReturn (p : Hub.Frame G) (d : Answer p.bridge univ) : Answer G univ := by
  let c := readBack G d.val
  have h : p.Separated c := by
    intro e he g hg hn x hx y hy ha
    apply readBack_ne p.sub_bridge d e g (p.endpoints _ he) (p.endpoints _ hg) hn x hx y hy
    rcases ha with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hp := p.of_separated h
  exact complete c (p.rebuild hp.1 hp.2)

def enlarged {K : SimpleGraph V} [DecidableRel K.Adj] (hs : G ≤ K)
    (U : Finset G.edgeSet) (d : Answer K univ) : Answer G U :=
  ⟨fun e => d.val ⟨e.val,edgeSet_mono hs e.property⟩,by
    rintro e _ g _ ⟨hn,x,hx,y,hy,ha⟩
    apply d.property (mem_univ _) (mem_univ _)
    exact ⟨fun eq => hn (Subtype.ext (congrArg (Subtype.val : K.edgeSet → Sym2 V) eq)),x,hx,y,hy,ha.imp_right (fun h => hs h)⟩⟩

end ErdosNesetrilDelta4.Construct
