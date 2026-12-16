module

public import ErdosNesetrilDelta4.Labels

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} [DecidableEq W] {t : ℕ} {D : SimpleGraph W}
  {U P H : Finset W} {x : W} {i : Fin t}
  {L : Finset (Label W t)} {T : W → Groups W t}

/-- Add all children of the first witness at once. They are computed from
the witness itself, so siblings never modify each other's positions. -/
theorem Census.expand (h : Census D U H L T) (check : Calm D U x (T x))
    (hx : x ∈ H) (hp : Tight D x (T x i) P)
    (hdis : Disjoint P H) (hstat : ∀ z ∈ H, Piece D (T z i) P) :
    Census D U (H ∪ P) (insert (i,insert x P) L)
      (fun y => if y ∈ P then rotated (T x) i x y else T y) := by
  let C := insert x P
  let a : Label W t := (i,C)
  let T' := fun y => if y ∈ P then rotated (T x) i x y else T y
  have hcx : x ∈ C := mem_insert_self _ _
  have hxp : x ∉ P := fun k => disjoint_left.mp hdis k hx
  have old (y : W) (hy : y ∈ H) : T' y = T y :=
    ite_eq_right fun hy' => disjoint_left.mp hdis hy' hy
  have child (y : W) (hy : y ∈ P) : T' y = rotated (T x) i x y := ite_eq_left hy
  have hopt := h.valid _ hx
  obtain ⟨_,hodd,rot⟩ := check.rotation hp
  have new (y : W) (hy : y ∈ P) : Tight D y (rotated (T x) i x y i) (C.erase y) :=
    (rot y (mem_insert_of_mem hy)).2.2
  have hno : a ∉ L := by
    intro ha
    obtain ⟨u,hu⟩ := hp.part.ne
    exact disjoint_left.mp hdis hu (h.support a ha (mem_insert_of_mem hu))
  have small (l : Label W t) (hl : l ∈ L) : (C ∩ l.2).card ≤ 1 := by
    have only (w : W) (hw : w ∈ C ∩ l.2) : w = x := by
      obtain ⟨hm,hs⟩ := mem_inter.mp hw
      exact (mem_insert.mp hm).resolve_right
        (fun h' => disjoint_left.mp hdis h' (h.support _ hl hs))
    exact card_le_one.mpr fun u hu v hv => (only u hu).trans (only v hv).symm
  have fresh (l : Label W t) (hl : l ∈ L) (Q : Finset W) (hq : Fits l.2 Q) : Q ≠ P := by
    rintro rfl
    obtain ⟨v,hv⟩ := hp.part.ne
    exact disjoint_left.mp hdis hv (h.support _ hl (hq.sub hv))
  have stable (j : Fin t) (Q : Finset W) (hs : ∀ z ∈ H, Piece D (T z j) Q)
      (hne : Q ≠ P) (z : W) (hz : z ∈ H ∪ P) : Piece D (T' z j) Q := by
    rcases mem_union.mp hz with k | k
    · rw [old _ k]
      exact hs _ k
    · rw [child _ k]
      exact hp.keep (hopt.free _) (mem_insert_of_mem k) (new _ k) (hs x hx) hne
  have residual (y : W) (hy : y ∈ H) (j : Fin t) (Q : Finset W) (hq : Piece D (T y j) Q)
      (hne : j = i → Q ≠ P) :
      (Disjoint Q (H ∪ P) ∧ ∀ z ∈ H ∪ P, Piece D (T' z j) Q) ∨
        ∃ K, (j,K) ∈ insert a L ∧ Fits K Q := by
    rcases h.classify _ hy _ _ hq with ⟨hd,hs⟩ | ⟨K,hK,hfit⟩
    · have hd' := h.no_overlap hy hq hstat (fun e => (hne e.symm).symm)
      have hne' : Q ≠ P := by
        intro eq
        obtain ⟨u,hu⟩ := hq.ne
        exact disjoint_left.mp hd' (eq ▸ hu) hu
      exact .inl ⟨disjoint_union_right.mpr ⟨hd,hd'.symm⟩,stable j Q hs hne'⟩
    · exact .inr ⟨K,mem_insert_of_mem hK,hfit⟩
  change Census D U (H ∪ P) (insert a L) T'
  constructor
  · intro y hy
    rcases mem_union.mp hy with k | k
    · rw [old _ k]
      exact h.valid _ k
    · rw [child _ k]
      exact (rot _ (mem_insert_of_mem k)).1
  · rw [card_union_of_disjoint hdis.symm,sum_insert hno,h.count]
    change _ = 1 + (((insert x P).card - 1) + _)
    rw [card_insert_of_notMem hxp]
    omega
  · intro l hl
    rcases mem_insert.mp hl with rfl | k
    · exact hodd
    · exact h.cycle _ k
  · intro l hl
    rcases mem_insert.mp hl with e | k
    · rw [e]
      exact insert_subset (mem_union_left _ hx) subset_union_right
    · exact Subset.trans (h.support _ k) subset_union_left
  · intro l hl m hm he
    rcases mem_insert.mp hl with el | kl <;> rcases mem_insert.mp hm with em | km
    · exact (he (el.trans em.symm)).elim
    · rw [el]
      exact small m km
    · rw [em,inter_comm]
      exact small l kl
    · exact h.separate _ kl _ km he
  · intro l hl
    rcases mem_insert.mp hl with e | k
    · subst l
      refine ⟨x,mem_union_left _ hx,hcx,?_⟩
      rw [old _ hx]
      change Tight D x (T x i) ((insert x P).erase x)
      rwa [erase_insert hxp]
    · obtain ⟨z,hz,hc,hh⟩ := h.witness _ k
      exact ⟨z,mem_union_left _ hz,hc,by rwa [old _ hz]⟩
  · intro y hy l hl
    rcases mem_insert.mp hl with e | k
    · subst l
      rcases mem_union.mp hy with m | m
      · refine ⟨P,by rw [old _ m]; exact hstat _ m,x,hcx,?_⟩
        exact (erase_insert hxp).symm
      · refine ⟨C.erase y,?_,y,mem_insert_of_mem m,rfl⟩
        rw [child _ m]
        exact (new _ m).part
    · rcases mem_union.mp hy with m | m
      · rw [old _ m]
        exact h.position _ m _ k
      · obtain ⟨Q,hq,hfit⟩ := h.position x hx l k
        rw [child _ m]
        exact ⟨Q,hp.keep (hopt.free _) (mem_insert_of_mem m) (new _ m) hq (fresh _ k _ hfit),hfit⟩
  · intro y hy j Q hq
    rcases mem_union.mp hy with m | m
    · rw [old _ m] at hq
      by_cases e : j = i ∧ Q = P
      · obtain ⟨rfl,rfl⟩ := e
        exact .inr ⟨C,mem_insert_self _ _,x,hcx,(erase_insert hxp).symm⟩
      exact residual _ m _ _ hq (fun he he' => e ⟨he,he'⟩)
    · rw [child _ m] at hq
      rcases hp.new_or_old (hopt.free _) (mem_insert_of_mem m) (new _ m) hq with ⟨rfl,he⟩ | hh
      · exact .inr ⟨C,mem_insert_self _ _,y,mem_insert_of_mem m,he⟩
      · exact residual _ hx _ _ hh.1 hh.2

/-- Termination is by the number of untested vertices. -/
theorem Census.complete [Fintype W] (h : Census D U H L T) (ht : 1 ≤ t)
    (hn : ¬ ∃ c : W → Fin (2*t), ProperOn D U c)
    (opt : ∀ z ∈ H, Optimal D U z (T z)) :
    ∃ (H' : Finset W) (L' : Finset (Label W t)) (T' : W → Groups W t),
      Census D U H' L' T' ∧ CompleteTests D H' L' T' ∧ (∀ z ∈ H', Optimal D U z (T' z)) := by
  generalize eq : Fintype.card W - H.card = n
  induction n using Nat.strongRecOn generalizing H L T with
  | ind n ih =>
    by_cases complete : CompleteTests D H L T
    · exact ⟨H,L,T,h,complete,opt⟩
    unfold CompleteTests at complete
    push Not at complete
    obtain ⟨z,hz,j,Q,hq,hnq⟩ := complete
    have hh := (h.classify _ hz _ _ hq.part).resolve_right (by
      rintro ⟨K,hK,hfit⟩
      exact hnq K hK hfit)
    have h' := h.expand ((opt z hz).calm ht hn) hz hq hh.1 hh.2
    have opt' : ∀ y ∈ H ∪ Q, Optimal D U y
        (if y ∈ Q then rotated (T z) j z y else T y) := by
      intro y hy
      by_cases hmem : y ∈ Q
      · rw [ite_eq_left hmem]
        exact ((optimal_rotation (opt z hz) ht hn hq).2.2 y (mem_insert_of_mem hmem)).1
      rw [ite_eq_right hmem]
      exact opt y ((mem_union.mp hy).resolve_right hmem)
    have lt : Fintype.card W - (H ∪ Q).card < n := by
      have hle := card_le_univ (H ∪ Q)
      have hpos := card_pos.mpr hq.part.ne
      rw [card_union_of_disjoint hh.1.symm] at hle ⊢
      omega
    exact ih _ lt h' opt' rfl

end ErdosNesetrilDelta4
