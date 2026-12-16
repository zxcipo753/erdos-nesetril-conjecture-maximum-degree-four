module

public import ErdosNesetrilDelta4.Expansion

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} [DecidableEq W] {t : ℕ} {D : SimpleGraph W}
  {U C P Q H : Finset W} {x y : W} {i : Fin t}
  {L : Finset (Label W t)} {T : W → Groups W t}

omit [DecidableEq W] in
lemma Piece.outside (h : Piece D U P) (hx : x ∈ U) (hn : x ∉ P) :
    contacts D P x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hy,ha⟩ := mem_contacts.mp hy
  exact hn (h.closed (h.sub hy) hy hx ha.symm)

omit [DecidableEq W] in
lemma Tight.miss (hp : Tight D x U P) (hq : Piece D U Q) (hne : Q ≠ P) :
    contacts D Q x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hy,ha⟩ := mem_contacts.mp hy
  have hm : y ∈ contacts D U x := mem_contacts.mpr ⟨hq.sub hy,ha⟩
  rw [← hp.both] at hm
  exact hne (hq.same hp.part hy (mem_contacts.mp hm).1)

lemma Census.other_path (h : Census D U H L T)
    (hl : (i,C) ∈ L) (hx : x ∈ H) (hy : y ∈ H)
    (hp : Tight D x (T x i) P) (hfp : Fits C P)
    (hq : Tight D y (T y i) Q) (hfq : Fits C Q)
    {R : Finset W} (hr : Piece D (T y i) R) (hne : R ≠ Q)
    (hpos : (contacts D R x).Nonempty) :
    EvenTreeSize D R ∧ (contacts D R x).card = 1 := by
  have hc := h.cycle _ hl
  rcases h.classify y hy i R hr with ⟨hd,hs⟩ | ⟨K,hK,hfit⟩
  · have hn : R ≠ P := by
      intro eq
      obtain ⟨a,ha⟩ := hp.part.ne
      exact disjoint_left.mp hd (eq.symm ▸ ha) (h.support _ hl (hfp.sub ha))
    rw [hp.miss (hs x hx) hn] at hpos
    exact (not_nonempty_empty hpos).elim
  · have hne' : (i,K) ≠ (i,C) := by
      intro he
      have eq : K = C := congrArg Prod.snd he
      subst K
      obtain ⟨a,ha⟩ := hfit.intersect hfq hc
      obtain ⟨ha,ha'⟩ := mem_inter.mp ha
      exact hne (hr.same hq.part ha ha')
    obtain ⟨S,hs,hfs⟩ := h.position x hx _ hK
    have hn : S ≠ P := h.distinct hK hl hne' hfs hfp
    have hle := hfs.change hfit D x
    rw [hp.miss hs hn,card_empty] at hle
    exact ⟨hfit.tree (h.cycle _ hK),le_antisymm hle (card_pos.mpr hpos)⟩

/-- The comparison rotation is arbitrary. It need not be a child of the tree. -/
theorem Census.transfer (h : Census D U H L T)
    (check : ∀ z ∈ H, Calm D U z (T z))
    (hl : (i,C) ∈ L) (hx : x ∈ H) (hy : y ∈ H)
    (hp : Tight D x (T x i) P) (hfp : Fits C P)
    (hq : Tight D y (T y i) Q) (hfq : Fits C Q)
    (hout : x ∉ insert y Q) (u : W) (hu : u ∈ insert y Q) :
    2 ≤ (contacts D ((insert y Q).erase u) x).card := by
  have hx' := h.valid _ hx
  have hy' := h.valid _ hy
  have hxy : x ≠ y := fun he => hout (mem_insert.mpr (.inl he))
  have hxq : x ∉ Q := fun hm => hout (mem_insert_of_mem hm)
  have hi : x ∉ T y i := by
    intro hi
    have hle := hfq.change hfp D x
    rw [hp.both,hp.two,hq.part.outside hi hxq,card_empty] at hle
    omega
  obtain ⟨j,hj⟩ := ((hy'.cover x).mp hx'.hole).resolve_left hxy
  have hji : j ≠ i := fun he => hi (he ▸ hj)
  have hs := pieceAt_piece D hj
  obtain ⟨K,hK,hfit⟩ := h.recorded hy hx hs (mem_pieceAt hj)
  obtain ⟨hopt,hcost,hnew⟩ := ((check y hy).rotation hq).2.2 u hu
  have hj' : Piece D (rotated (T y) i y u j) (pieceAt D (T y j) x) := by
    unfold rotated
    rwa [Function.update_of_ne hji]
  have hi' : x ∉ rotated (T y) i y u i := by
    simp [rotated,hxy,hi]
  by_contra! bad
  have best : State D U u (shifted (rotated (T y) i y u) i j x) →
      NoGain D (rotated (T y) i y u) (shifted (rotated (T y) i y u) i j x) := by
    intro hstate
    have h₁ := congrArg Prod.fst hcost
    have h₂ := congrArg Prod.snd hcost
    change total (firstCost D) (rotated (T y) i y u) = total (firstCost D) (T y) at h₁
    change total (edgesIn D) (rotated (T y) i y u) = total (edgesIn D) (T y) at h₂
    unfold NoGain
    rw [h₁,h₂]
    exact (check y hy).relocate i u j x hstate
  apply transfer_contradiction hopt best hi' hj' (hfit.tree (h.cycle _ hK)) (mem_pieceAt hj)
  intro R hR hpos
  have hr := mem_pieces.mp hR
  rcases hq.new_or_old (hy'.free i) hu hnew hr with ⟨_,he⟩ | ⟨hold,hd⟩
  · subst R
    have hc := ((check y hy).rotation hq).2.1
    have hpos' := card_pos.mpr hpos
    exact ⟨hc.path hu,by omega⟩
  · exact h.other_path hl hx hy hp hfp hq hfq hold (hd rfl) hpos

theorem Census.three (h : Census D U H L T)
    (check : ∀ z ∈ H, Calm D U z (T z))
    (hl : (i,C) ∈ L) (hx : x ∈ H) (hy : y ∈ H)
    (hp : Tight D x (T x i) P) (hfp : Fits C P)
    (hq : Tight D y (T y i) Q) (hfq : Fits C Q)
    (hout : x ∉ insert y Q) : 3 ≤ (contacts D (insert y Q) x).card := by
  have hle := hfq.change hfp D x
  rw [hp.both,hp.two] at hle
  have hpos := card_pos.mp (show 0 < (contacts D Q x).card by omega)
  have hpos' := hpos.mono (contacts_mono D (subset_insert y Q) x)
  exact (transfer_iff _ _ _ hpos').mp (h.transfer check hl hx hy hp hfp hq hfq hout)

noncomputable def testsAt (D : SimpleGraph W) (H : Finset W) (T : W → Groups W t)
    (l : Label W t) : Finset W :=
  H.filter fun x => ∃ P, Tight D x (T x l.1) P ∧ Fits l.2 P

theorem Census.support_weight (h : Census D U H L T)
    (check : ∀ z ∈ H, Calm D U z (T z))
    (p : W → ℚ) (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) → (∑ x ∈ Q, p x) ≤ 8/5)
    (l : Label W t) (hl : l ∈ L) :
    (∑ x ∈ testsAt D H T l, p x) ≤ ((l.2.card - 1 : ℕ) : ℚ) := by
  obtain ⟨i,C⟩ := l
  let X := testsAt D H T (i,C)
  have hsub : X ⊆ H := filter_subset _ _
  have hc : OddCircuit D C := h.cycle _ hl
  have chooseCenter (x : W) : ∃ a : W, x ∈ X → a ∈ C ∧ Tight D x (T x i) (C.erase a) := by
    by_cases hx : x ∈ X
    · obtain ⟨P,hp,a,ha,he⟩ := (mem_filter.mp hx).2
      exact ⟨a,fun _ => ⟨ha,he ▸ hp⟩⟩
    · exact ⟨x,fun h' => (hx h').elim⟩
  let f := fun x => (chooseCenter x).choose
  have hf (x : W) (hx : x ∈ X) : f x ∈ C := ((chooseCenter x).choose_spec hx).1
  have atx (x : W) (hx : x ∈ X) : Tight D x (T x i) (C.erase (f x)) :=
    ((chooseCenter x).choose_spec hx).2
  have fits (x : W) (hx : x ∈ X) : Fits C (C.erase (f x)) := ⟨_,hf x hx,rfl⟩
  have fix (x : W) (hx : x ∈ X) (hm : x ∈ C) : f x = x := by
    by_contra hne
    exact (h.valid _ (hsub hx)).free i ((atx x hx).part.sub (mem_erase.mpr ⟨Ne.symm hne,hm⟩))
  have hd (x : W) (hx : x ∈ X) : OddCircuit D (replaceCenter C f x) :=
    ((check _ (hsub hx)).rotation (atx x hx)).2.1
  have out (x : W) (hx : x ∈ X) (hxc : x ∉ C) : 3 ≤ (contacts D C x).card := by
    obtain ⟨y,hy,hyc,hy'⟩ := h.witness _ hl
    have hot : x ∉ insert y (C.erase y) := by rwa [insert_erase hyc]
    have ht' := h.three check hl (hsub hx) hy (atx _ hx) (fits _ hx) hy'
      ⟨y,hyc,rfl⟩ hot
    rwa [insert_erase hyc] at ht'
  have tr (y : W) (hy : y ∈ X) (x : W) (hx : x ∈ X) (ho : x ∉ replaceCenter C f y) :
      3 ≤ (contacts D (replaceCenter C f y) x).card :=
    h.three check hl (hsub hx) (hsub hy) (atx _ hx) (fits _ hx) (atx _ hy) (fits _ hy) ho
  have join := fun x hx y hy => support_join hf fix hc.regular
    (fun z hz => (hd z hz).regular) out tr (x := x) (y := y) hx hy
  have hp := path_weight_bound p f hcl hf hc.regular hc.size join
  have hpos := card_pos.mpr hc.ne
  change (∑ x ∈ X, p x) ≤ ((C.card - 1 : ℕ) : ℚ)
  rwa [Nat.cast_sub hpos,Nat.cast_one]

end ErdosNesetrilDelta4
