module

public import ErdosNesetrilDelta4.SearchModel

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree.Model

open Finset

variable {V : Type*} [DecidableEq V] {r : ℕ} (M : Model V r)

abbrev Plus (V : Type*) := V ⊕ (V × Fin 32)

def old : V ↪ Plus V := ⟨Sum.inl,Sum.inl_injective⟩

def buds (x : V) : Finset (Fin 32) := univ.filter fun i => i.val < 4 - (M.A x).card

lemma buds_size (x : V) : (M.buds x).card = 4 - (M.A x).card := by
  symm
  conv => lhs; rw [← card_range (4 - (M.A x).card)]
  refine (card_bij (s := M.buds x) (t := range (4 - (M.A x).card))
    (fun i _ => i.val) (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ he => Fin.ext he) ?_).symm
  intro i hi
  have h := mem_range.mp hi
  exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

def branches (x : V) : Finset (Plus V) :=
  (M.buds x).image fun i => Sum.inr (x,i)

def grown : Plus V → Finset (Plus V)
  | .inl x => (M.A x).map old ∪ M.branches x
  | .inr (x,i) => if i ∈ M.buds x then {Sum.inl x} else ∅

def lifted : Plus V → Finset (Plus V)
  | .inl x => (M.R x).map old
  | .inr _ => ∅

def price : Plus V → Plus V → ℕ
  | .inl x, .inl y => M.w x y
  | _, _ => 0

@[simp] lemma from_old (x y : V) : Sum.inl y ∈ M.grown (.inl x) ↔ y ∈ M.A x := by
  simp [grown,branches,old]

@[simp] lemma red_old (x y : V) : Sum.inl y ∈ M.lifted (.inl x) ↔ y ∈ M.R x := by
  simp [lifted,old]

lemma new_bound (x : V × Fin 32) : (M.grown (.inr x)).card ≤ 1 := by
  obtain ⟨x,i⟩ := x
  rw [grown]
  split <;> simp

lemma new_full (x : V) : (M.grown (.inl x)).card = 4 := by
  have hd : Disjoint ((M.A x).map old) (M.branches x) := by
    rw [disjoint_left]
    simp [branches,old]
  have hi : Function.Injective (fun i : Fin 32 => (Sum.inr (x,i) : Plus V)) :=
    fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2
  rw [grown,card_union_of_disjoint hd,card_map,branches,card_image_of_injective _ hi,buds_size]
  have := M.four x
  omega

lemma overlap {x y : V} (hne : x ≠ y) :
    M.grown (.inl x) ∩ M.grown (.inl y) = (M.A x ∩ M.A y).map old := by
  ext z
  cases z with
  | inl z => simp [old]
  | inr z =>
    obtain ⟨z,k⟩ := z
    simp [grown,branches,old]
    grind

lemma same_hits (x y : V) : hits M.grown (.inl x) (.inl y) = (hits M.A x y).map old := by
  ext z
  cases z with
  | inl z =>
    by_cases h : z = x
    · simp [hits,old,h]
    simp [hits,old,M.overlap h]
  | inr z =>
    have hb := (card_le_card (inter_subset_left (s₁ := M.grown (.inr z))
      (s₂ := M.grown (.inl x)))).trans (M.new_bound z)
    have hn : ¬2 ≤ (M.grown (.inr z) ∩ M.grown (.inl x)).card := by omega
    simp [hits,old,hn]

lemma lower (L : List (Plus V × Plus V)) (hc : Covers M.lifted L) :
    10 ≤ L.length ∧ 3850 < total M.price L := by
  let project : Plus V × Plus V → List (V × V)
    | (.inl x,.inl y) => [(x,y)]
    | _ => []
  have sub : Covers M.R (L.flatMap project) := by
    intro x y h
    rcases hc _ _ ((M.red_old x y).mpr h) with he|he
    · exact .inl (List.mem_flatMap.mpr ⟨_,he,List.mem_singleton.mpr rfl⟩)
    · exact .inr (List.mem_flatMap.mpr ⟨_,he,List.mem_singleton.mpr rfl⟩)
  have aux (T : List (Plus V × Plus V)) :
      (T.flatMap project).length ≤ T.length ∧
      total M.w (T.flatMap project) = total M.price T := by
    induction T with
    | nil => exact ⟨le_rfl,rfl⟩
    | cons e T ih =>
      obtain ⟨x,y⟩ := e
      unfold total at ih ⊢
      rcases x with x|x <;> rcases y with y|y
      · have hp : project (Sum.inl x, Sum.inl y) = [(x, y)] := rfl
        have hpr : M.price (Sum.inl x) (Sum.inl y) = M.w x y := rfl
        rw [List.flatMap_cons,hp,List.cons_append,List.nil_append,List.length_cons,
          List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,hpr,ih.2]
        exact ⟨Nat.succ_le_succ ih.1,rfl⟩
      · have hp : project (Sum.inl x, Sum.inr y) = [] := rfl
        have hpr : M.price (Sum.inl x) (Sum.inr y) = 0 := rfl
        rw [List.flatMap_cons,hp,List.nil_append,List.length_cons,
          List.map_cons,List.sum_cons,hpr,zero_add,ih.2]
        exact ⟨ih.1.trans (Nat.le_succ _),rfl⟩
      · have hp : project (Sum.inr x, Sum.inl y) = [] := rfl
        have hpr : M.price (Sum.inr x) (Sum.inl y) = 0 := rfl
        rw [List.flatMap_cons,hp,List.nil_append,List.length_cons,
          List.map_cons,List.sum_cons,hpr,zero_add,ih.2]
        exact ⟨ih.1.trans (Nat.le_succ _),rfl⟩
      · have hp : project (Sum.inr x, Sum.inr y) = [] := rfl
        have hpr : M.price (Sum.inr x) (Sum.inr y) = 0 := rfl
        rw [List.flatMap_cons,hp,List.nil_append,List.length_cons,
          List.map_cons,List.sum_cons,hpr,zero_add,ih.2]
        exact ⟨ih.1.trans (Nat.le_succ _),rfl⟩
  have hh := M.bad _ sub
  exact ⟨hh.1.trans (aux L).1,(aux L).2 ▸ hh.2⟩

/-- Complete every old neighborhood once. A second application also
completes the new neighbors of the chosen root. -/
def pad : Model (Plus V) r where
  A := M.grown
  R := M.lifted
  w := M.price
  rev := by
    rintro (x|⟨x,i⟩) (y|⟨y,j⟩)
    · exact fun h => (M.from_old _ _).mpr (M.rev ((M.from_old _ _).mp h))
    all_goals
      simp [grown,branches,old]
      grind
  loop := by
    rintro (x|⟨x,i⟩)
    · simpa using M.loop x
    simp [grown]
    split_ifs <;> simp
  flip := by
    rintro (x|x) (y|y)
    · exact fun h => (M.red_old _ _).mpr (M.flip ((M.red_old _ _).mp h))
    all_goals simp [lifted,old]
  sub := by
    rintro (x|x) (y|y)
    · exact fun h => (M.from_old _ _).mpr (M.sub ((M.red_old _ _).mp h))
    all_goals simp [lifted,old]
  four := by
    rintro (x|x)
    · exact (M.new_full x).le
    exact (M.new_bound x).trans (by decide)
  cap := by
    rintro (x|x)
    · rw [lifted,card_map]; exact M.cap x
    simp [lifted]
  two := by
    rintro (x|x) (y|y) h
    · have hn : x ≠ y := fun he => h (congrArg Sum.inl he)
      rw [M.overlap hn,card_map]
      exact M.two hn
    · exact (card_le_card inter_subset_right).trans ((M.new_bound y).trans (by decide))
    all_goals exact (card_le_card inter_subset_left).trans ((M.new_bound x).trans (by decide))
  clean := by
    rintro (x|x) (y|y) z h
    · have hm := (M.red_old x y).mp h
      have hn : x ≠ y := by rintro rfl; exact M.loop x (M.sub hm)
      intro hx hy
      have hz := mem_inter.mpr ⟨hx,hy⟩
      rw [M.overlap hn] at hz
      obtain ⟨t,ht,_⟩ := mem_map.mp hz
      exact M.clean hm (mem_inter.mp ht).1 (mem_inter.mp ht).2
    all_goals simp [lifted,old] at h
  meet := by
    rintro (x|x) (y|y) (a|a) (b|b) h k
    · simpa only [from_old] using M.meet ((M.red_old _ _).mp h) ((M.red_old _ _).mp k)
    all_goals simp [lifted,old] at h k
  pay := by
    rintro (x|x) (y|y) h
    · rw [price,M.same_hits,card_map]
      exact M.pay ((M.red_old _ _).mp h)
    all_goals simp [lifted,old] at h
  bad := M.lower

lemma ready [Fintype V] (v : V) (hv : (M.R v).card = r) :
    ∃ z, (M.pad.pad.R z).card = r ∧ (M.pad.pad.A z).card = 4 ∧
      (∀ i ∈ M.pad.pad.A z, (M.pad.pad.A i).card = 4) ∧
      32 ≤ Fintype.card (Plus (Plus V)) := by
  refine ⟨.inl (.inl v),?_,M.pad.new_full _,?_,?_⟩
  · change (M.pad.lifted (.inl (.inl v))).card = r
    rw [lifted,card_map]
    change (M.lifted (.inl v)).card = r
    rw [lifted,card_map,hv]
  · intro i hi
    change i ∈ M.pad.grown (.inl (.inl v)) at hi
    rcases mem_union.mp (show i ∈ (M.pad.A (.inl v)).map old ∪ M.pad.branches (.inl v) from hi)
      with ho|hb
    · obtain ⟨x,_,rfl⟩ := mem_map.mp ho
      exact M.pad.new_full x
    obtain ⟨j,hj,_⟩ := mem_image.mp hb
    have hj' : j.val < 4 - (M.grown (.inl v)).card := (mem_filter.mp hj).2
    rw [M.new_full] at hj'
    omega
  · let g : Fin 32 → Plus (Plus V) := fun j => .inr (.inl v,j)
    have hin : Function.Injective g := fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hin

end ErdosNesetrilDelta4.Appendix.Tree.Model
