module

public import ErdosNesetrilDelta4.RAMWalk

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Board

open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {V : Type*} [LinearOrder α] {G : SimpleGraph V} {U : Finset G.edgeSet}
  {f : V ↪ α} {b : Board α}

def code (f : V ↪ α) (e : G.edgeSet) : α × α :=
  Sym2.lift ⟨fun x y => name (f x) (f y),fun _ _ => swap _ _⟩ e.val

lemma unname (x y : α) : s((name x y).1,(name x y).2) = s(x,y) := by
  rcases le_total x y with h|h
  · simp [name,min_eq_left h,max_eq_right h]
  simp only [name,min_eq_right h,max_eq_left h]
  exact Sym2.eq_swap

lemma name_eq {a b x y : α} : name a b = name x y ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  constructor
  · intro h
    apply Sym2.eq_iff.mp
    rw [← unname a b,h,unname]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact swap _ _

lemma code_site {x y : V} (h : G.Adj x y) : code f (site h) = name (f x) (f y) := rfl

lemma code_inj (f : V ↪ α) (G : SimpleGraph V) :
    Function.Injective (fun e : G.edgeSet => code f e) := by
  intro e d
  obtain ⟨x,y,h,rfl⟩ := site_cases e
  obtain ⟨u,v,k,rfl⟩ := site_cases d
  simp only [code_site,name_eq,site_eq_iff,f.injective.eq_iff,imp_self]

lemma code_end (e : G.edgeSet) (a : α) :
    endpoint (code f e) a ↔ ∃ x ∈ e.val, f x = a := by
  obtain ⟨x,y,h,rfl⟩ := site_cases e
  rw [code_site,endpoint_name]
  simp [site,Sym2.mem_iff,or_and_right,exists_or,eq_comm]

lemma code_eq (e : G.edgeSet) (x y : V) :
    code f e = name (f x) (f y) ↔ e.val = s(x,y) := by
  obtain ⟨u,v,h,rfl⟩ := site_cases e
  rw [code_site,name_eq]
  change _ ↔ s(u,v) = s(x,y)
  simp only [Sym2.eq_iff,f.injective.eq_iff]

structure Represents (b : Board α) (f : V ↪ α) (G : SimpleGraph V) (U : Finset G.edgeSet) : Prop where
  live : ∀ a, a ∈ b.live ↔ ∃ x, f x = a
  ends : ∀ a c, b.edge a c → a ∈ b.live ∧ c ∈ b.live
  edge : ∀ x y, b.edge (f x) (f y) ↔ G.Adj x y
  sites : b.sites = U.image (code f)

namespace Represents

variable (h : b.Represents f G U)
include h

lemma mem (x : V) : f x ∈ b.live := (h.live _).mpr ⟨x,rfl⟩

lemma active (e : G.edgeSet) : code f e ∈ b.sites ↔ e ∈ U := by
  rw [h.sites,mem_image]
  exact ⟨fun ⟨_,hx,eq⟩ => code_inj _ _ eq ▸ hx,fun he => ⟨_,he,rfl⟩⟩

lemma has (x y : V) :
    name (f x) (f y) ∈ b.sites ↔ ∃ e ∈ U, e.val = s(x,y) := by
  simp only [h.sites,mem_image,code_eq]

lemma pair {a c : α} (hm : name a c ∈ b.sites) :
    ∃ x y : V, f x = a ∧ f y = c ∧ ∃ h : G.Adj x y, site h ∈ U := by
  rw [h.sites] at hm
  obtain ⟨e,he,eq⟩ := mem_image.mp hm
  obtain ⟨x,y,g,rfl⟩ := site_cases e
  rcases name_eq.mp (show name (f x) (f y) = name a c from eq) with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨x,y,l,r,g,he⟩
  exact ⟨y,x,r,l,g.symm,by rwa [site_swap]⟩

lemma conflict {e d : G.edgeSet} (he : e ∈ U) (hd : d ∈ U) :
    b.conflict.Adj (code f e) (code f d) ↔ (conflictGraph G).Adj e d := by
  constructor
  · rintro ⟨_,_,hn,a,ha,c,hc,g⟩
    obtain ⟨x,hx,rfl⟩ := (code_end _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (code_end _ _).mp hc
    refine ⟨fun eq => hn (congrArg (code f) eq),x,hx,y,hy,?_⟩
    rw [h.edge,h.edge] at g
    exact g.imp (fun heq => f.injective heq) (fun p => p.elim id Adj.symm)
  rintro ⟨hn,x,hx,y,hy,g⟩
  exact ⟨(h.active _).mpr he,(h.active _).mpr hd,(code_inj f G).ne hn,
    f x,(code_end _ _).mpr ⟨x,hx,rfl⟩,f y,(code_end _ _).mpr ⟨y,hy,rfl⟩,
    g.imp (congrArg f) (fun a => .inl ((h.edge _ _).mpr a))⟩

lemma pulls {v : Ink α} (hv : b.Good v) :
    ProperOn (conflictGraph G) U (fun e => v (code f e)) := by
  intro e he d hd ha
  exact hv ((h.active _).mpr he) ((h.active _).mpr hd) ((h.conflict he hd).mpr ha)

lemma pushes {d : G.edgeSet → Palette} (hd : ProperOn (conflictGraph G) U d) :
    ∃ v, b.Good v ∧ ∀ e, v (code f e) = d e := by
  let v : Ink α := fun a => if k : ∃ e : G.edgeSet, code f e = a then d k.choose else 0
  have eq (e : G.edgeSet) : v (code f e) = d e := by
    have k : ∃ y : G.edgeSet, code f y = code f e := ⟨e,rfl⟩
    exact (dite_eq_left k).trans (congrArg d (code_inj f G k.choose_spec))
  refine ⟨v,?_,eq⟩
  intro a ha c hc g
  rw [h.sites] at ha hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
  rw [eq,eq]
  exact hd hx hy ((h.conflict hx hy).mp g)

lemma count [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {e : G.edgeSet} (he : e ∈ U) :
    b.count (code f e) = (Search.neighbors (conflictGraph G) U e).card := by
  have eq : contacts b.conflict b.sites (code f e) =
      (contacts (conflictGraph G) U e).image (code f) := by
    ext z
    rw [mem_contacts,h.sites,mem_image,mem_image]
    constructor
    · rintro ⟨⟨d,hd,rfl⟩,ha⟩
      exact ⟨d,mem_contacts.mpr ⟨hd,(h.conflict he hd).mp ha⟩,rfl⟩
    rintro ⟨d,hd,rfl⟩
    obtain ⟨hd,ha⟩ := mem_contacts.mp hd
    exact ⟨⟨d,hd,rfl⟩,(h.conflict he hd).mpr ha⟩
  rw [Board.count,eq,card_image_of_injective _ (code_inj _ _),Search.neighbors_exact]

end Represents
end ErdosNesetrilDelta4.RAM.Board
