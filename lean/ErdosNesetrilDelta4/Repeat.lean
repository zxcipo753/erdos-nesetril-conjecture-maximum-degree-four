module

public import ErdosNesetrilDelta4.Weights
public import ErdosNesetrilDelta4.Matching

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} {M : Finset W}

/-- A clique inside M has at most one unit of reciprocal closed-degree weight. -/
lemma closed_degree_clique (D : SimpleGraph W) {Q : Finset W} (hs : Q ⊆ M)
    (h : D.IsClique (Q : Set W)) :
    (∑ x ∈ Q, (1 : ℚ)/((contacts D M x).card + 1 : ℚ)) ≤ 1 := by
  rcases Q.eq_empty_or_nonempty with he | hne
  · simp [he]
  have hpos : (0 : ℚ) < Q.card := by exact_mod_cast card_pos.mpr hne
  have bound (x : W) (hx : x ∈ Q) :
      (1 : ℚ)/((contacts D M x).card + 1 : ℚ) ≤ (1 : ℚ)/Q.card := by
    have hsub : Q.erase x ⊆ contacts D M x := by
      intro y hy
      obtain ⟨hn,hy⟩ := mem_erase.mp hy
      exact mem_contacts.mpr ⟨hs hy,h hx hy hn.symm⟩
    apply one_div_le_one_div_of_le hpos
    have hh : Q.card ≤ (contacts D M x).card + 1 := by
      rw [← card_erase_add_one hx]
      exact Nat.succ_le_succ (card_le_card hsub)
    exact_mod_cast hh
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self hpos.ne']

/-- Equation (repeat). If all lists containing a color formed a clique,
summing first by color would give at most the palette size. -/
theorem repeat_pair (D : SimpleGraph W) (M : Finset W)
    (L : W → Finset Palette) (P : Finset Palette) (hs : ∀ x ∈ M, L x ⊆ P)
    (h : (P.card : ℚ) < ∑ x ∈ M, (L x).card / ((contacts D M x).card + 1 : ℚ)) :
    ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ ¬D.Adj x y ∧ ∃ c ∈ L x, c ∈ L y := by
  by_contra hn
  let X := fun c => M.filter fun x => c ∈ L x
  let w := fun x => (1 : ℚ)/((contacts D M x).card + 1 : ℚ)
  have bound (c : Palette) (_hc : c ∈ P) : (∑ x ∈ X c, w x) ≤ 1 := by
    apply closed_degree_clique D (filter_subset _ _)
    intro x hx y hy he
    obtain ⟨hx,hxc⟩ := mem_filter.mp hx
    obtain ⟨hy,hyc⟩ := mem_filter.mp hy
    by_contra ha
    exact hn ⟨x,hx,y,hy,he,ha,c,hxc,hyc⟩
  have hle := sum_le_sum bound
  rw [← sum_memberships P X M (fun _ _ => filter_subset _ _) w,
    sum_const,nsmul_eq_mul,mul_one] at hle
  apply h.not_ge
  refine le_trans (le_of_eq ?_) hle
  refine sum_congr rfl fun x hx => ?_
  have he : (P.filter fun c => x ∈ X c) = L x := by
    ext c
    rw [mem_filter]
    exact ⟨fun k => (mem_filter.mp k.2).2,fun k => ⟨hs x hx k,mem_filter.mpr ⟨hx,k⟩⟩⟩
  rw [he]
  unfold w
  rw [← mul_div_assoc,mul_one]

lemma spoke_ratio_five {n d : ℕ} (h : 2*d + 3 ≤ n) :
    (2 : ℚ) < n / (d + 1 : ℚ) := by
  have h' : 2*(d : ℚ) + 3 ≤ n := by exact_mod_cast h
  rw [lt_div_iff₀ (by positivity : (0 : ℚ) < d+1)]
  linarith

lemma spoke_ratio_six {n d : ℕ} (h : 3*d + 2 ≤ n) (hd : 1 ≤ d) :
    (5 : ℚ)/2 ≤ n / (d + 1 : ℚ) := by
  have h' : 3*(d : ℚ) + 2 ≤ n := by exact_mod_cast h
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < d+1)]
  linarith

lemma spoke_ratio_second {n d e : ℕ} (h : 3*d + 1 ≤ n) (hd : 1 ≤ d) (he : e ≤ d) :
    (2 : ℚ) ≤ n / (e + 1 : ℚ) ∧ (e < d → (3 : ℚ) < n / (e + 1 : ℚ)) := by
  have h' : 3*(d : ℚ) + 1 ≤ n := by exact_mod_cast h
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have he' : (e : ℚ) ≤ d := by exact_mod_cast he
  constructor
  · rw [le_div_iff₀ (by positivity : (0 : ℚ) < e+1)]
    linarith
  · intro hlt
    have hlt' : (e : ℚ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [lt_div_iff₀ (by positivity : (0 : ℚ) < e+1)]
    linarith

/-- The first reuse works for eight spokes at c=5 or at least six at c=6. -/
theorem first_repeat (D : SimpleGraph W) (M : Finset W) (L : W → Finset Palette)
    (P : Finset Palette) (hs : ∀ x ∈ M, L x ⊆ P)
    (h₁ : ∀ x ∈ M, 1 ≤ (contacts D M x).card)
    (hc : (P.card = 15 ∧ M.card = 8 ∧ ∀ x ∈ M, 2*(contacts D M x).card + 3 ≤ (L x).card) ∨
      (P.card = 14 ∧ 6 ≤ M.card ∧ ∀ x ∈ M, 3*(contacts D M x).card + 2 ≤ (L x).card)) :
    ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ ¬D.Adj x y ∧ ∃ c ∈ L x, c ∈ L y := by
  apply repeat_pair D M L P hs
  rcases hc with ⟨hp,hm,hl⟩ | ⟨hp,hm,hl⟩
  · have h := sum_le_sum (s := M) (fun x hx => (spoke_ratio_five (hl x hx)).le)
    apply lt_of_lt_of_le _ h
    rw [sum_const,nsmul_eq_mul,hp,hm]
    norm_num
  · have h := sum_le_sum (s := M) (fun x hx => spoke_ratio_six (hl x hx) (h₁ x hx))
    apply lt_of_lt_of_le _ h
    rw [sum_const,nsmul_eq_mul,hp]
    have h' : (6 : ℚ) ≤ M.card := by exact_mod_cast hm
    norm_num
    linarith

/-- One surviving row mate with a strict degree loss is already sufficient. -/
theorem second_repeat [DecidableEq W] (D : SimpleGraph W) (M S : Finset W) (L : W → Finset Palette)
    (P : Finset Palette) (hs : ∀ x ∈ S, L x ⊆ P)
    (hm : S ⊆ M) (hc : S.card = 6) (hp : P.card = 13)
    (h₁ : ∀ x ∈ S, 1 ≤ (contacts D M x).card)
    (hl : ∀ x ∈ S, 3*(contacts D M x).card + 1 ≤ (L x).card)
    (hdrop : ∃ x ∈ S, (contacts D S x).card < (contacts D M x).card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬D.Adj x y ∧ ∃ c ∈ L x, c ∈ L y := by
  apply repeat_pair D S L P hs
  obtain ⟨x,hx,hx'⟩ := hdrop
  have r (y : W) (hy : y ∈ S) :=
    spoke_ratio_second (hl y hy) (h₁ y hy) (card_le_card (contacts_mono D hm y))
  have hsum := sum_le_sum (s := S.erase x) (fun y hy => (r y (mem_erase.mp hy).2).1)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx,hc] at hsum
  have hrt := (r x hx).2 hx'
  rw [hp,← add_sum_erase S _ hx]
  norm_num at hsum ⊢
  linarith

end ErdosNesetrilDelta4
