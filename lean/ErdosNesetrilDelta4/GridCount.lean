module

public import ErdosNesetrilDelta4.Grid

@[expose] public section

namespace ErdosNesetrilDelta4.Patch.Grid

open Finset MvPolynomial

abbrev Code := Fin 4 × Equiv.Perm (Fin 4)

def decode (c : Code) : Equiv.Perm (Fin 5) :=
  Equiv.Perm.decomposeFin.symm (c.1.castSucc,c.2)

lemma first (c : Code) : decode c 0 = c.1.castSucc :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

lemma inj : Function.Injective decode := by
  intro c d h
  have eq : (c.1.castSucc,c.2) = (d.1.castSucc,d.2) :=
    Equiv.Perm.decomposeFin.symm.injective h
  exact Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj eq).1) (Prod.mk.inj eq).2

lemma all_codes (p : Equiv.Perm (Fin 5)) (h : (p 0).val < 4) :
    ∃ c : Code, decode c = p := by
  obtain ⟨⟨i,q⟩,he⟩ := Equiv.Perm.decomposeFin.symm.surjective p
  rw [← he,Equiv.Perm.decomposeFin_symm_apply_zero] at h
  let j : Fin 4 := ⟨i.val,h⟩
  have hi : j.castSucc = i := Fin.ext rfl
  refine ⟨(j,q),?_⟩
  change Equiv.Perm.decomposeFin.symm (j.castSucc,q) = p
  rw [hi,he]

noncomputable def survivors : Finset Point := by
  classical
  exact box.filter (fun s => eval (value s) polynomial ≠ 0)

theorem survivors_eq : survivors = univ.image (pattern ∘ decode) := by
  ext s
  rw [survivors,mem_filter,proper_iff,mem_image]
  constructor
  · rintro ⟨hs,hp⟩
    obtain ⟨p,hl,he⟩ := perm_of_point hs hp
    obtain ⟨c,hc⟩ := all_codes p hl
    exact ⟨c,mem_univ _,by rw [Function.comp_apply,hc,he]⟩
  · rintro ⟨c,_,rfl⟩
    have hl : (decode c 0).val < 4 := by rw [first]; exact c.1.isLt
    exact ⟨pattern_mem _ hl,pattern_proper _⟩

theorem ninety_six : survivors.card = 96 := by
  rw [survivors_eq,card_image_of_injective _ (pattern_injective.comp inj),card_univ]
  unfold Code
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_perm,Fintype.card_fin]
  decide

end ErdosNesetrilDelta4.Patch.Grid
