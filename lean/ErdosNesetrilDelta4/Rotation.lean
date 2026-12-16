module

public import ErdosNesetrilDelta4.Bipartition

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} [DecidableEq W] {D : SimpleGraph W}
  {C : Finset W} {x y : W}

lemma erase_self_contacts (D : SimpleGraph W) (C : Finset W) (x : W) :
    contacts D (C.erase x) x = contacts D C x := by
  rw [contacts_erase,erase_eq_of_notMem]
  exact fun h => D.irrefl (mem_contacts.mp h).2

lemma edges_erase (D : SimpleGraph W) (hx : x ∈ C) :
    edgesIn D (C.erase x) + (contacts D C x).card = edgesIn D C := by
  have h := edgesIn_insert D (notMem_erase x C)
  rwa [insert_erase hx,erase_self_contacts,eq_comm] at h

lemma exchange_feasible (hx : x ∈ C) (hy : y ∈ C) (ha : D.Adj x y)
    (hb : BipartiteOn D (C.erase x)) (hd : (contacts D C x).card = 2) :
    BipartiteOn D (C.erase y) := by
  have hxy := mem_erase.mpr ⟨ha.ne,hx⟩
  have hm : (C.erase y).erase x ⊆ C.erase x := by
    intro z hz
    simp only [mem_erase] at hz ⊢
    exact ⟨hz.1,hz.2.2⟩
  have hdeg : (contacts D ((C.erase y).erase x) x).card ≤ 1 := by
    rw [erase_self_contacts,contacts_erase,card_erase_of_mem (mem_contacts.mpr ⟨hy,ha⟩),hd]
  have h := (hb.mono hm).leaf (notMem_erase _ _) hdeg
  rwa [insert_erase hxy] at h

/-- Each component after the exchange contains a neighbor of y other than x. -/
lemma exchange_components (hx : x ∈ C) (hy : y ∈ C) (ha : D.Adj x y)
    (hl : Linked D (C.erase x)) (hd : (contacts D C x).card = 2) :
    (pieces D (C.erase y)).card + 1 ≤ (contacts D C y).card := by
  have hpos : 0 < (contacts D (C.erase y) x).card := by
    rw [contacts_erase, card_erase_of_mem (mem_contacts.mpr ⟨hy,ha⟩), hd]
    decide
  obtain ⟨w,hw⟩ := card_pos.mp hpos
  obtain ⟨hw,hxw⟩ := mem_contacts.mp hw
  have meets (P : Finset W) (hP : P ∈ pieces D (C.erase y)) :
      ∃ i ∈ P, i ≠ x ∧ D.Adj y i := by
    have hp := mem_pieces.mp hP
    obtain ⟨v,hv⟩ : ∃ v ∈ P, v ≠ x := by
      obtain ⟨v,hv⟩ := hp.ne
      by_cases e : v = x
      · subst v
        exact ⟨w,hp.closed (hp.sub hv) hv hw hxw,hxw.ne.symm⟩
      exact ⟨v,hv,e⟩
    obtain ⟨hv,hne⟩ := hv
    by_contra! hn
    have hcl : ClosedIn D (C.erase x) (· ∈ P) := by
      intro i hi h j hj hij
      have hne' : j ≠ y := by
        rintro rfl
        exact hn i h (mem_erase.mp hi).1 hij.symm
      exact hp.closed (hp.sub h) h (mem_erase.mpr ⟨hne',(mem_erase.mp hj).2⟩) hij
    have hv' : v ∈ C.erase x := mem_erase.mpr ⟨hne,(mem_erase.mp (hp.sub hv)).2⟩
    have h' := hl.propagate hcl hv' hv (mem_erase.mpr ⟨ha.ne.symm,hy⟩)
    exact notMem_erase _ _ (hp.sub h')
  let R := fun i => i ≠ x ∧ D.Adj y i
  have step (P : Finset W) (hP : P ∈ pieces D (C.erase y)) : 1 ≤ (P.filter R).card := by
    obtain ⟨i,hi,hi'⟩ := meets P hP
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
  have sum : ∑ P ∈ pieces D (C.erase y), (P.filter R).card =
      ((C.erase y).filter R).card := by
    have h := (sum_pieces D (C.erase y) fun i => if R i then (1 : ℕ) else 0).symm
    have hc (T : Finset W) : (∑ i ∈ T, if R i then (1 : ℕ) else 0) = (T.filter R).card := by
      rw [sum_boole, Nat.cast_id]
    rw [hc] at h
    convert h using 1
    exact sum_congr rfl fun P _ => (hc P).symm
  have eq : (C.erase y).filter R = (contacts D C y).erase x := by
    ext i
    simp only [mem_filter,mem_erase,R,mem_contacts]
    have hne' : D.Adj y i → i ≠ y := fun h => h.ne.symm
    grind
  have hle := sum_le_sum step
  rw [sum,eq,card_erase_of_mem (mem_contacts.mpr ⟨hx,ha.symm⟩)] at hle
  have hpos' := card_pos.mpr (show (contacts D C y).Nonempty from
    ⟨x,mem_contacts.mpr ⟨hx,ha.symm⟩⟩)
  simp only [sum_const,smul_eq_mul,mul_one] at hle
  omega

noncomputable def firstCost (D : SimpleGraph W) (S : Finset W) :=
  edgesIn D S + bonus D S

/-- This order agrees with lexicographic order on the two natural coordinates. -/
def Best (a b c d : ℕ) : Prop := c ≤ a → a = c ∧ b ≤ d

lemma exchange_step (hl : Linked D C) (hn : ¬ BipartiteOn D C)
    (hx : x ∈ C) (hy : y ∈ C) (ha : D.Adj x y)
    (hb : BipartiteOn D (C.erase x)) (hd : (contacts D C x).card = 2)
    (hmin : Best (firstCost D (C.erase x)) (edgesIn D (C.erase x))
      (firstCost D (C.erase y)) (edgesIn D (C.erase y))) :
    (contacts D C y).card = 2 ∧
    firstCost D (C.erase y) = firstCost D (C.erase x) ∧
    edgesIn D (C.erase y) = edgesIn D (C.erase x) := by
  have hb' := exchange_feasible hx hy ha hb hd
  have h2 := blocked_two hb' (notMem_erase _ _) (by rwa [insert_erase hy])
  rw [erase_self_contacts] at h2
  have hlinked := blocked_linked hl hx hn hb hd
  have hcomp := exchange_components hx hy ha hlinked hd
  have h₁ := edges_erase D hx
  have h₂ := edges_erase D hy
  have h₃ := card_erase_add_one hx
  have h₄ := card_erase_add_one hy
  have hbonus := exchange_bonus (T := C.erase y) (m := (contacts D C y).card - 2)
    hlinked (by omega) (by omega) (by omega)
  unfold firstCost at hmin ⊢
  obtain ⟨hfirst,hsecond⟩ := hmin (by omega)
  omega

/-- Propagate the exchange equality through the entire component. -/
theorem rotation_closure (hl : Linked D C) (hn : ¬ BipartiteOn D C)
    (hx : x ∈ C) (hb : BipartiteOn D (C.erase x)) (hd : (contacts D C x).card = 2)
    (hmin : ∀ y ∈ C, BipartiteOn D (C.erase y) →
      Best (firstCost D (C.erase x)) (edgesIn D (C.erase x))
        (firstCost D (C.erase y)) (edgesIn D (C.erase y))) :
    ∀ y ∈ C, BipartiteOn D (C.erase y) ∧ (contacts D C y).card = 2 ∧
      firstCost D (C.erase y) = firstCost D (C.erase x) ∧
      edgesIn D (C.erase y) = edgesIn D (C.erase x) := by
  let P := fun y => BipartiteOn D (C.erase y) ∧ (contacts D C y).card = 2 ∧
      firstCost D (C.erase y) = firstCost D (C.erase x) ∧
      edgesIn D (C.erase y) = edgesIn D (C.erase x)
  have hcl : ClosedIn D C P := by
    rintro a ha ⟨hb',hd',hf,he⟩ b hb'' hab
    have h := exchange_feasible ha hb'' hab hb' hd'
    have hm := hmin b hb'' h
    rw [← hf,← he] at hm
    obtain ⟨h₁,h₂,h₃⟩ := exchange_step hl hn ha hb'' hab hb' hd' hm
    exact ⟨h,h₁,h₂.trans hf,h₃.trans he⟩
  exact fun _ hy => hl.propagate hcl hx ⟨hb,hd,rfl,rfl⟩ hy

end ErdosNesetrilDelta4
