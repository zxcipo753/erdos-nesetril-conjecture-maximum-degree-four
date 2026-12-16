module

public import ErdosNesetrilDelta4.Padding

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree

open Finset

abbrev Edge := ℕ × ℕ
abbrev Table := ℕ → Finset ℕ

def link (A : Table) (a b : ℕ) : Table :=
  fun x => if x = a then insert b (A x) else if x = b then insert a (A x) else A x

def build (L : List Edge) : Table :=
  L.foldr (fun e A => link A e.1 e.2) (fun _ => ∅)

def openSide (A R : Table) (x y : ℕ) : Bool :=
  decide ((A x).card < 4) &&
    decide (∀ i ∈ A x, i ∉ R y ∧ (A i ∩ A y).card < 2)

def canLink (A R : Table) (x y : ℕ) : Bool :=
  decide (y ∈ A x) || (openSide A R x y && openSide A R y x)

def canMark (r : ℕ) (A R : Table) (p : Edge) : Bool :=
  decide ((R p.1).card < r ∧ (R p.2).card < r ∧ (A p.1 ∩ A p.2).card = 0) &&
    canLink A R p.1 p.2

def price (A : Table) (p : Edge) : ℕ :=
  2520 / (6+(hits A p.1 p.2).card)

def acceptable (A : Table) (L : List Edge) : Bool :=
  decide (L.length < 10 ∨ (L.map (price A)).sum ≤ 3850)

variable {V : Type*} [DecidableEq V] {r : ℕ}

/-- Only decoded addresses can occur in an actual branch. In particular we
need no promise about the values at unused column indices. -/
structure View (V : Type*) [DecidableEq V] (r : ℕ) where
  M : Model V r
  f : ℕ → V
  live : ℕ → Prop
  inj : ∀ {i j}, live i → live j → f i = f j → i = j

namespace View

variable (d : View V r) {A R : Table} {a b x y : ℕ} {p : Edge}

def Fits (A : Table) (T : V → Finset V) : Prop :=
  ∀ ⦃i j⦄, j ∈ A i → d.live i ∧ d.live j ∧ d.f j ∈ T (d.f i)

def Actual (T : V → Finset V) (p : Edge) : Prop :=
  d.live p.1 ∧ d.live p.2 ∧ d.f p.2 ∈ T (d.f p.1)

abbrev Marked (p : Edge) := d.Actual d.M.R p
abbrev Present (p : Edge) := d.Actual d.M.A p

def Holds (L : List Edge) : Prop := ∀ p ∈ L, d.Marked p

def Represents (L : List Edge) : Prop :=
  ∀ x y, y ∈ d.M.R x → ∃ p ∈ L, (d.f p.1 = x ∧ d.f p.2 = y) ∨
    (d.f p.1 = y ∧ d.f p.2 = x)

variable {d} {T : V → Finset V}

lemma Fits.linked (h : d.Fits A T) (hs : ∀ {i j}, j ∈ T i → i ∈ T j)
    (hp : d.Actual T (x,y)) : d.Fits (link A x y) T := by
  intro i j hj
  unfold link at hj
  split at hj
  · subst i
    rcases mem_insert.mp hj with rfl|hk
    · exact hp
    exact h hk
  split at hj
  · subst i
    rcases mem_insert.mp hj with rfl|hk
    · exact ⟨hp.2.1,hp.1,hs hp.2.2⟩
    exact h hk
  exact h hj

lemma build_ok (hs : ∀ {i j}, j ∈ T i → i ∈ T j) {L : List Edge}
    (hl : ∀ p ∈ L, d.Actual T p) : d.Fits (build L) T := by
  induction L with
  | nil => exact fun _ _ h => False.elim (notMem_empty _ h)
  | cons p L ih =>
    exact (ih (fun e he => hl e (List.mem_cons_of_mem _ he))).linked hs (hl p List.mem_cons_self)

lemma Fits.bound (h : d.Fits A T) (x : ℕ) : (A x).card ≤ (T (d.f x)).card := by
  apply card_le_card_of_injOn d.f (fun _ hi => (h hi).2.2)
  exact fun _ hi _ hj => d.inj (h hi).2.1 (h hj).2.1

lemma Fits.common (h : d.Fits A T) (x y : ℕ) :
    (A x ∩ A y).card ≤ (T (d.f x) ∩ T (d.f y)).card := by
  apply card_le_card_of_injOn d.f
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(h hx).2.2,(h hy).2.2⟩
  exact fun _ hi _ hj => d.inj (h (mem_inter.mp hi).1).2.1 (h (mem_inter.mp hj).1).2.1

lemma Fits.absent (h : d.Fits A T) (hy : d.live y) (hn : y ∉ A x) :
    d.f y ∉ (A x).image d.f := by
  intro he
  obtain ⟨z,hz,eq⟩ := mem_image.mp he
  exact hn (d.inj (h hz).2.1 hy eq ▸ hz)

lemma Fits.room (h : d.Fits A T) (hp : d.Actual T (x,y)) (hn : y ∉ A x) :
    (A x).card < (T (d.f x)).card := by
  have sub : (A x).image d.f ⊆ T (d.f x) := image_subset_iff.mpr fun _ hi => (h hi).2.2
  have ht := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨_,hp.2.2,h.absent hp.2.1 hn⟩)
  rw [card_image_of_injOn (fun _ hi _ hj => d.inj (h hi).2.1 (h hj).2.1)] at ht
  exact ht

lemma Fits.hit_bound (h : d.Fits A d.M.A) (hx : d.live x) :
    (hits A x y).card ≤ (hits d.M.A (d.f x) (d.f y)).card := by
  apply card_le_card_of_injOn d.f
  · intro z hz
    obtain ⟨hy,hn,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(h hy).2.2,fun e => hn (d.inj (h hy).2.1 hx e),
      hc.trans (h.common z x)⟩
  exact fun _ hi _ hj => d.inj (h (mem_filter.mp hi).1).2.1 (h (mem_filter.mp hj).1).2.1

lemma Fits.side (h : d.Fits A d.M.A) (hr : d.Fits R d.M.R)
    (hp : d.Present (x,y)) (hn : y ∉ A x) (hn' : x ∉ A y) :
    openSide A R x y = true := by
  rw [openSide,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  refine ⟨(h.room hp hn).trans_le (d.M.four _),?_⟩
  intro i hi
  have hi' := (h hi).2.2
  have hne : d.f i ≠ d.f y := fun eq => by
    have hiy : i = y := d.inj (h hi).2.1 hp.2.1 eq
    exact hn (hiy ▸ hi)
  have hx : d.f x ∈ d.M.A (d.f i) ∩ d.M.A (d.f y) :=
    mem_inter.mpr ⟨d.M.rev hi',d.M.rev hp.2.2⟩
  have su : (A i ∩ A y).image d.f ⊆ d.M.A (d.f i) ∩ d.M.A (d.f y) := by
    apply image_subset_iff.mpr
    intro z hz
    exact mem_inter.mpr ⟨(h (mem_inter.mp hz).1).2.2,(h (mem_inter.mp hz).2).2.2⟩
  have lt := card_lt_card ((ssubset_iff_of_subset su).mpr ⟨_,hx,
    fun he => h.absent hp.1 hn' (image_mono d.f inter_subset_right he)⟩)
  rw [card_image_of_injOn (fun _ hu _ hv => d.inj (h (mem_inter.mp hu).1).2.1
    (h (mem_inter.mp hv).1).2.1)] at lt
  exact ⟨fun he => d.M.clean (hr he).2.2 (d.M.rev hp.2.2) (d.M.rev hi'),
    lt.trans_le (d.M.two hne)⟩

def Mirror (A : Table) : Prop := ∀ ⦃x y⦄, y ∈ A x → x ∈ A y

lemma Mirror.join (h : Mirror A) (x y : ℕ) : Mirror (link A x y) := by
  intro a b hb
  have back : b ∈ A a → a ∈ A b := fun hab => h hab
  unfold link at hb ⊢
  grind

lemma mirror_build (L : List Edge) : Mirror (build L) := by
  induction L with
  | nil => exact fun _ _ h => False.elim (notMem_empty _ h)
  | cons p L ih => exact ih.join p.1 p.2

lemma Fits.allow (h : d.Fits A d.M.A) (hr : d.Fits R d.M.R) (hm : Mirror A)
    (hp : d.Present (x,y)) : canLink A R x y = true := by
  rw [canLink,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true]
  by_cases hn : y ∈ A x
  · exact Or.inl hn
  have hn' : x ∉ A y := fun hx => hn (hm hx)
  exact Or.inr ⟨h.side hr hp hn hn',h.side hr ⟨hp.2.1,hp.1,d.M.rev hp.2.2⟩ hn' hn⟩

lemma marked_present (h : d.Marked p) : d.Present p := ⟨h.1,h.2.1,d.M.sub h.2.2⟩

lemma Fits.choose (h : d.Fits A d.M.A) (hr : d.Fits R d.M.R) (hm : Mirror A)
    (hs : Mirror R) (hp : d.Marked p) (hn : p.2 ∉ R p.1) :
    canMark r A R p = true := by
  rw [canMark,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨(hr.room hp hn).trans_le (d.M.cap _),
    (hr.room ⟨hp.2.1,hp.1,d.M.flip hp.2.2⟩ (fun he => hn (hs he))).trans_le (d.M.cap _),
    card_eq_zero.mpr ?_⟩,h.allow hr hm (marked_present hp)⟩
  apply eq_empty_of_forall_notMem
  intro i hi
  exact d.M.clean hp.2.2 (h (mem_inter.mp hi).1).2.2 (h (mem_inter.mp hi).2).2.2

lemma reject {L : List Edge} (h : d.Fits A d.M.A) (hl : d.Holds L)
    (hc : d.Represents L) : acceptable A L = false := by
  let g := fun p : Edge => (d.f p.1,d.f p.2)
  have hm : Covers d.M.R (L.map g) := by
    intro i j hij
    obtain ⟨p,hp,hp'⟩ := hc _ _ hij
    rcases hp' with he|he
    · exact .inl (List.mem_map.mpr ⟨p,hp,Prod.ext he.1 he.2⟩)
    · exact .inr (List.mem_map.mpr ⟨p,hp,Prod.ext he.1 he.2⟩)
  obtain ⟨hs,hw⟩ := d.M.bad _ hm
  rw [List.length_map] at hs
  have bound (T : List Edge) (ht : d.Holds T) :
      total d.M.w (T.map g) ≤ (T.map (price A)).sum := by
    induction T with
    | nil => exact le_rfl
    | cons p T ih =>
      have hp := ht p List.mem_cons_self
      have hle := h.hit_bound (y := p.2) hp.1
      exact Nat.add_le_add ((d.M.pay hp.2.2).trans
        (Nat.div_le_div_left (Nat.add_le_add_left hle 6) (by omega)))
        (ih fun e he => ht e (List.mem_cons_of_mem _ he))
  have lt := hw.trans_le (bound L hl)
  rw [acceptable,decide_eq_false_iff_not]
  omega

end View
end ErdosNesetrilDelta4.Appendix.Tree
