module

public import ErdosNesetrilDelta4.GridCount

@[expose] public section

namespace ErdosNesetrilDelta4.Patch.Grid

open Finset

/-- The last coordinate in the permutation of one element is forced. -/
abbrev Index := Fin 4 × Fin 4 × Fin 3 × Fin 2

def key (r : Index) : Code :=
  (r.1,Equiv.Perm.decomposeFin.symm (r.2.1,Equiv.Perm.decomposeFin.symm
    (r.2.2.1,Equiv.Perm.decomposeFin.symm (r.2.2.2,Equiv.refl _))))

lemma key_bij : Function.Bijective key := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ he
    simp only [key,Prod.mk.injEq,Equiv.apply_eq_iff_eq,and_true] at he
    exact Prod.ext he.1 (Prod.ext he.2.1 (Prod.ext he.2.2.1 he.2.2.2))
  · simp only [Index,Code,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin]
    decide

def binomial (m a : ℕ) : ℤ := (-1 : ℤ)^(m-a) * Nat.choose m a

def numerator (s : Point) : ℤ :=
  (∏ i, binomial (powers i) (s i)) *
    ∏ e ∈ factors, ((s e.2 : ℤ) - s e.1)

def term (r : Index) : ℤ := numerator (pattern (decode (key r)))

def values : Fin 4 → Fin 4 → ℤ :=
  ![![9510507144806400,-47552535724032000,95105071448064000,-95105071448064000],
    ![-7132880358604800,106993205379072000,-285315214344192000,320979616137216000],
    ![-71328803586048000,23776267862016000,237762678620160000,-356644017930240000],
    ![95105071448064000,-118881339310080000,-23776267862016000,118881339310080000]]

/-- Split into independent four-by-four blocks. Each leaf evaluates a single
integer product with ten binomial factors and 42 signed differences. -/
lemma block0 (b : Fin 4) (c : Fin 3) (d : Fin 2) : term (0,b,c,d) = values 0 b := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

lemma block1 (b : Fin 4) (c : Fin 3) (d : Fin 2) : term (1,b,c,d) = values 1 b := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

lemma block2 (b : Fin 4) (c : Fin 3) (d : Fin 2) : term (2,b,c,d) = values 2 b := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

lemma block3 (b : Fin 4) (c : Fin 3) (d : Fin 2) : term (3,b,c,d) = values 3 b := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

lemma at_index (r : Index) : term r = values r.1 r.2.1 := by
  obtain ⟨a,b,c,d⟩ := r
  fin_cases a
  · exact block0 b c d
  · exact block1 b c d
  · exact block2 b c d
  · exact block3 b c d

theorem integer_sum : (∑ s ∈ survivors, numerator s) = 14265760717209600 := by
  rw [survivors_eq,sum_image (pattern_injective.comp inj).injOn]
  have he : (∑ r, term r) = ∑ c : Code, numerator ((pattern ∘ decode) c) :=
    Fintype.sum_equiv (Equiv.ofBijective key key_bij) _ _ (fun _ => rfl)
  rw [← he]
  simp only [at_index]
  change (∑ r : Fin 4 × Fin 4 × Fin 3 × Fin 2, values r.1 r.2.1) = _
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Fin.sum_univ_succ,values]

theorem factorial_product : (∏ i, Nat.factorial (powers i)) = 2377626786201600 := by
  decide +kernel

end ErdosNesetrilDelta4.Patch.Grid
