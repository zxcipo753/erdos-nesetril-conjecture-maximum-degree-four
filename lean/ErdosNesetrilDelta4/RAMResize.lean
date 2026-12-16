module

public import ErdosNesetrilDelta4.RAMPeel

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Board

open Finset SimpleGraph Construct
open scoped Classical

variable {α : Type*} {V : Type*} [LinearOrder α] [Fintype α] [LinearOrder V] [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset G.edgeSet}
  {f : V ↪ α} {b c : Board α}

omit [LinearOrder V] in
lemma reset_rep {l : Finset α} {r : α → α → Prop}
    (v : ∀ a, a ∈ l ↔ ∃ x, f x = a) (s : ∀ a d, r a d → a ∈ l ∧ d ∈ l)
    (e : ∀ x y, r (f x) (f y) ↔ G.Adj x y) :
    (reset l r).Represents f G univ := by
  refine ⟨v,s,e,?_⟩
  ext z
  change z ∈ univ.filter (fun p => p.1 < p.2 ∧ r p.1 p.2) ↔ _
  rw [mem_filter_univ,mem_image]
  rcases z with ⟨a,d⟩
  constructor
  · rintro ⟨lt,hr⟩
    obtain ⟨la,ld⟩ := s a d hr
    obtain ⟨x,rfl⟩ := (v _).mp la
    obtain ⟨y,rfl⟩ := (v _).mp ld
    refine ⟨site ((e _ _).mp hr),mem_univ _,?_⟩
    change name (f x) (f y) = _
    exact Prod.ext (min_eq_left (le_of_lt lt)) (max_eq_right (le_of_lt lt))
  rintro ⟨z,_,hz⟩
  obtain ⟨x,y,h,rfl⟩ := site_cases z
  change name (f x) (f y) = (a,d) at hz
  rcases lt_or_gt_of_ne (f.injective.ne h.ne) with l|l
  · simp only [name,min_eq_left l.le,max_eq_right l.le,Prod.mk.injEq] at hz
    obtain ⟨rfl,rfl⟩ := hz
    exact ⟨l,(e _ _).mpr h⟩
  simp only [name,min_eq_right l.le,max_eq_left l.le,Prod.mk.injEq] at hz
  obtain ⟨rfl,rfl⟩ := hz
  exact ⟨l,(e _ _).mpr h.symm⟩

def restrictTo (f : V ↪ α) (S : Finset V) : (S : Set V) ↪ α :=
  ⟨fun x => f x.val,f.injective.comp Subtype.val_injective⟩

variable {S : Finset V} {F : SimpleGraph (S : Set V)} [DecidableRel F.Adj]

omit [Fintype α] [LinearOrder V] [Fintype V] [DecidableRel G.Adj] [DecidableRel F.Adj] in
lemma code_survives (f : V ↪ α) {e : G.edgeSet} {d : F.edgeSet}
    (eq : Sym2.map Subtype.val d.val = e.val) : code (restrictTo f S) d = code f e := by
  obtain ⟨x,y,g,rfl⟩ := site_cases d
  have ex : e.val = s(x.val,y.val) := eq.symm
  exact ((code_eq (f := f) e x.val y.val).mpr ex).symm

namespace Represents

omit [Fintype α] [LinearOrder V] [Fintype V] [DecidableRel G.Adj] in
lemma outside {e : G.edgeSet} (k : c.Represents (restrictTo f S) F univ)
    (hc : code f e ∈ c.sites) : ∀ x ∈ e.val, x ∈ S := by
  intro x hx
  rw [k.sites] at hc
  obtain ⟨d,_,eq⟩ := mem_image.mp hc
  have hm := (code_end (f := f) e (f x)).mpr ⟨x,hx,rfl⟩
  rw [← eq] at hm
  obtain ⟨a,_,ea⟩ := (code_end _ _).mp hm
  exact (f.injective (show f a.val = f x from ea)) ▸ a.property

omit [Fintype α] [Fintype V] [DecidableRel G.Adj] in
lemma read_child (k : c.Represents (restrictTo f S) F univ)
    (hs : G.induce (S : Set V) ≤ F) (v : Ink α) {e : G.edgeSet}
    (he : code f e ∈ c.sites) :
    readBack (F := F) G (fun d => v (code (restrictTo f S) d)) e = v (code f e) := by
  obtain ⟨d,eq⟩ := survive hs (k.outside he)
  exact (readBack_eq _ _ d eq).trans (congrArg v (code_survives _ eq))

variable (h : b.Represents f G U)
include h

omit [LinearOrder V] [Fintype V] [DecidableRel G.Adj] in
lemma restrict_rep {l : Finset α} {r : α → α → Prop}
    (sub : l ⊆ b.live) (mem : ∀ x, f x ∈ l ↔ x ∈ S)
    (ends : ∀ a d, r a d → a ∈ l ∧ d ∈ l)
    (e : ∀ x y : (S : Set V), r (f x.val) (f y.val) ↔ F.Adj x y) :
    (reset l r).Represents (restrictTo f S) F univ := by
  apply reset_rep _ ends e
  intro a
  constructor
  · intro ha
    obtain ⟨x,rfl⟩ := (h.live _).mp (sub ha)
    exact ⟨⟨x,(mem _).mp ha⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact (mem _).mpr x.property

omit [Fintype α] [Fintype V] [DecidableRel G.Adj] in
lemma retained (k : c.Represents (restrictTo f S) F univ)
    (hs : G.induce (S : Set V) ≤ F) (keep : ∀ e ∈ U, ∀ x ∈ e.val, x ∈ S) :
    b.Extends c := by
  have sub : b.sites ⊆ c.sites := by
    rw [h.sites]
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨d,eq⟩ := survive hs (keep e he)
    rw [← code_survives f eq,k.active]
    exact mem_univ _
  refine ⟨by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp,?_⟩
  intro v hv
  let d := Construct.retained hs U keep ⟨_,k.pulls hv⟩
  obtain ⟨w,hw,eq⟩ := h.pushes d.property
  refine ⟨w,hw,?_⟩
  intro e he hc
  rw [h.sites] at he
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  exact (eq x).trans (k.read_child hs v hc)

omit [Fintype α] [LinearOrder V] [Fintype V] [DecidableRel G.Adj] in
lemma free_iff (x : V) : b.free ![f x] ↔ Construct.Free U x := by
  have eq (e : G.edgeSet) : endpoint (code f e) (f x) ↔ x ∈ e.val := by
    simp only [code_end,f.injective.eq_iff,exists_eq_right]
  constructor
  · exact fun a e he hx => a.2 _ ((h.active _).mpr he) ((eq _).mpr hx)
  intro a
  refine ⟨h.mem _,?_⟩
  intro z hz
  rw [h.sites] at hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  exact fun hy => a _ he ((eq _).mp hy)

lemma drop {q : Fin 1 → α} (t : b.free q) :
    ∃ S : Finset V, S.card < Fintype.card V ∧
    (b.dropOne q).Represents (restrictTo f S) (G.induce (S : Set V)) univ ∧
    b.Extends (b.dropOne q) := by
  obtain ⟨x,l⟩ := (h.live _).mp t.1
  let S := univ.erase x
  have keep : ∀ e ∈ U, ∀ y ∈ e.val, y ∈ S := by
    intro e he y hy
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact t.2 _ ((h.active _).mpr he) ((code_end _ _).mpr ⟨_,hy,l⟩)
  have k : (b.dropOne q).Represents (restrictTo f S) (G.induce (S : Set V)) univ := by
    unfold dropOne
    apply h.restrict_rep (erase_subset _ _)
    · intro y
      simp [S,← l,h.mem,f.injective.eq_iff]
    · rintro a d ⟨ha,hd,hg⟩
      exact ⟨mem_erase.mpr ⟨ha,(h.ends _ _ hg).1⟩,mem_erase.mpr ⟨hd,(h.ends _ _ hg).2⟩⟩
    intro a d
    have m (z : (S : Set V)) : f z.val ≠ q 0 := l ▸ f.injective.ne (mem_erase.mp z.property).1
    rw [h.edge]
    exact ⟨fun p => p.2.2, fun p => ⟨m a, m d, p⟩⟩
  exact ⟨S,by simpa [S] using card_erase_lt_of_mem (mem_univ x),k,h.retained k le_rfl keep⟩

end Represents
end ErdosNesetrilDelta4.RAM.Board
