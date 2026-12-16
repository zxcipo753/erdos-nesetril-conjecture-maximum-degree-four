module

public import ErdosNesetrilDelta4.RAMResize

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Board.Represents

open Finset SimpleGraph Construct
open scoped Classical

variable {α : Type*} {V : Type*} [LinearOrder α] [Fintype α] [LinearOrder V] [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset G.edgeSet}
  {f : V ↪ α} {b c : Board α} (h : b.Represents f G U)
include h

omit [LinearOrder V] in
lemma join_iff (p : Fin 2 → V) : b.join (f ∘ p) ↔ Join G p := by
  simp only [Board.join,Join,Function.comp_apply,h.mem,true_and,h.edge,h.degree,
    ne_eq,f.injective.eq_iff]

lemma link {q : Fin 2 → α} (t : b.join q) :
    ∃ (x y : V) (ne : x ≠ y), ¬ G.Adj x y ∧ G.degree x ≤ 3 ∧ G.degree y ≤ 3 ∧
      (b.add q).Represents f (addLink G x y ne) univ ∧ b.Extends (b.add q) := by
  obtain ⟨x,l⟩ := (h.live _).mp t.1
  obtain ⟨y,r⟩ := (h.live _).mp t.2.1
  have eq : f ∘ ![x,y] = q := by funext i; fin_cases i <;> assumption
  obtain ⟨hne,hn,hx,hy⟩ := (h.join_iff ![x,y]).mp (eq.symm ▸ t)
  let F := addLink G x y hne
  have k : (b.add q).Represents f F univ := by
    unfold Board.add
    apply reset_rep h.live
    · intro a d g
      rcases g with g|⟨ga,gd⟩|⟨ga,gd⟩
      · exact h.ends _ _ g
      · rw [ga,gd]; exact ⟨t.1,t.2.1⟩
      rw [ga,gd]; exact ⟨t.2.1,t.1⟩
    intro a d
    simp only [← l,← r,h.edge,f.injective.eq_iff]; exact Iff.rfl
  have le : G ≤ F := addLink_le hne
  have sub : b.sites ⊆ (b.add q).sites := by
    rw [h.sites]
    intro z hz
    obtain ⟨e,_,rfl⟩ := mem_image.mp hz
    let d : F.edgeSet := ⟨e.val,edgeSet_mono le e.property⟩
    exact (k.active d).mpr (mem_univ _)
  refine ⟨x,y,hne,hn,hx,hy,by convert k,by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp,?_⟩
  intro v hv
  let d := enlarged le U ⟨_,k.pulls hv⟩
  obtain ⟨w,hw,ew⟩ := h.pushes d.property
  refine ⟨w,hw,?_⟩
  intro e he _
  rw [h.sites] at he
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  exact ew a

lemma eligible (p : Fin 2 → V) : b.hubs (f ∘ p) ↔ Eligible G p := by
  simp only [Board.hubs,Eligible,Function.comp_apply,h.mem,true_and,ne_eq,
    f.injective.eq_iff,h.common]
  constructor
  · rintro ⟨ne,lo,k⟩
    refine ⟨ne,by convert lo,?_⟩
    intro x y n a
    have z := k (f x) (f y) (h.mem _) (h.mem _) (f.injective.ne n)
    rw [h.common] at z
    convert z (by convert a)
  rintro ⟨ne,lo,k⟩
  refine ⟨ne,by convert lo,?_⟩
  intro x y hx hy n a
  obtain ⟨u,rfl⟩ := (h.live _).mp hx
  obtain ⟨v,rfl⟩ := (h.live _).mp hy
  rw [h.common] at a ⊢
  convert k u v (fun eq => n (congrArg f eq)) (by convert a)

lemma frame_rep (p : Hub.Frame G) {q : Fin 2 → α} (l : f p.a = q 0) (r : f p.b = q 1) :
    (b.bridge q).Represents (restrictTo f p.outside) p.bridge univ := by
  have ext (x : V) : f x ∈ b.exterior q ↔ x ∈ p.outside := by
    simp only [Board.exterior,Hub.Frame.outside,Hub.Frame.rows,Hub.Frame.hubs,
      mem_sdiff,mem_union,mem_insert,mem_singleton,h.mem,mem_univ,true_and,
      ← l,← r,f.injective.eq_iff,Board.common,mem_inter,Board.near,mem_filter_univ,
      h.edge,mem_neighborFinset]
  unfold Board.bridge
  apply h.restrict_rep sdiff_subset ext (fun _ _ e => ⟨e.1,e.2.1⟩)
  intro x y
  have m (z : (p.outside : Set V)) : f z.val ∈ b.exterior q := (ext _).mpr z.property
  have extra (u : V) (z : (p.outside : Set V)) : z.val ∈ p.extra u ↔ G.Adj u z.val := by
    have z' : z.val ∉ p.rows := fun he =>
      (mem_sdiff.mp z.property).2 (mem_union_right _ he)
    rw [Hub.Frame.extra,mem_sdiff,and_iff_left z',mem_neighborFinset]
  simp only [m,true_and,← l,← r,h.edge]
  change _ ↔ G.Adj x.val y.val ∨
    (x.val ∈ p.extra p.a ∧ y.val ∈ p.extra p.b) ∨ (y.val ∈ p.extra p.a ∧ x.val ∈ p.extra p.b)
  simp only [extra]

omit [Fintype α] in
lemma rebuild (p : Hub.Frame G)
    (k : c.Represents (restrictTo f p.outside) p.bridge univ) : b.Extends c := by
  have eq (e : G.edgeSet) : code f e ∈ c.sites ↔ e ∈ p.E := by
    constructor
    · intro he
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro g
      rcases mem_union.mp g with a|a
      · obtain ⟨x,hx,hxe⟩ := Hub.mem_touch.mp a
        exact (mem_sdiff.mp (k.outside he _ hxe)).2 (mem_union_left _ hx)
      obtain ⟨x,hx,hxe⟩ := Hub.mem_touch.mp a
      exact (mem_sdiff.mp (k.outside he _ hxe)).2 (mem_union_right _ hx)
    intro he
    obtain ⟨d,ed⟩ := survive p.sub_bridge (p.endpoints _ he)
    rw [← code_survives f ed,k.active]
    exact mem_univ _
  constructor
  · have sub : b.sites \ c.sites ⊆ (univ \ p.E).image (code f) := by
      intro z hz
      obtain ⟨hu,hc⟩ := mem_sdiff.mp hz
      rw [h.sites] at hu
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,mt (eq x).mpr hc⟩)
    exact (card_le_card sub).trans (card_image_le.trans p.local_size)
  intro v hv
  let d : Answer p.bridge univ := ⟨_,k.pulls hv⟩
  have sep : p.Separated (readBack G d.val) := by
    intro e he g hg ne x hx y hy ha
    apply readBack_ne p.sub_bridge d e g (p.endpoints _ he) (p.endpoints _ hg) ne x hx y hy
    rcases ha with a|a|a
    · exact .inl a
    · exact .inr (.inl a)
    exact .inr (.inr (.inl a))
  obtain ⟨ha,hb⟩ := p.of_separated sep
  obtain ⟨z,hz,keep⟩ := p.rebuild ha hb
  obtain ⟨a,ok,eval⟩ := h.pushes (hz.mono (subset_univ U))
  refine ⟨a,ok,?_⟩
  intro e he hc
  rw [h.sites] at he
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  exact (eval x).trans ((keep _ ((eq _).mp hc)).trans (k.read_child p.sub_bridge v hc))

lemma bridge {q : Fin 2 → α} (hr : ∀ x, G.degree x = 4) (a : Active G U) (t : b.hubs q) :
    ∃ p : Hub.Frame G, (b.bridge q).Represents (restrictTo f p.outside) p.bridge univ ∧
      b.Extends (b.bridge q) := by
  obtain ⟨x,l⟩ := (h.live _).mp t.1
  obtain ⟨y,r⟩ := (h.live _).mp t.2.1
  have eq : f ∘ ![x,y] = q := by funext i; fin_cases i <;> assumption
  have z := (h.eligible ![x,y]).mp (eq.symm ▸ t)
  let p : Hub.Frame G := ⟨x,y,z.1,hr,U,a,z.2.1,z.2.2⟩
  have k := h.frame_rep p l r
  exact ⟨p,k,h.rebuild p k⟩

end ErdosNesetrilDelta4.RAM.Board.Represents
