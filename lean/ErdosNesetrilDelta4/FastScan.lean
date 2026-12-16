module

public import ErdosNesetrilDelta4.FastGraph

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Fast

open Finset ErdosNesetrilDelta4.Appendix.Tree

def buildVec (f : ℕ → ℕ) : ℕ → Vec20 ℕ
  | 0 => Vec20.const 0
  | k + 1 => (buildVec f k).set k (f k)

lemma get_buildVec (f : ℕ → ℕ) : ∀ {k i : ℕ}, k ≤ 20 → i < k → (buildVec f k).get i = f i
  | 0, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | k + 1, i, hk, hi => by
    unfold buildVec
    by_cases he : i = k
    · subst he
      exact Vec20.get_set_eq _ (by omega) _
    · rw [Vec20.get_set_ne _ (by omega) (by omega) (Ne.symm he)]
      exact get_buildVec f (by omega) (by omega)

def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumRange f k + f k

lemma sumRange_eq_sum (f : ℕ → ℕ) : ∀ k, sumRange f k = ∑ i ∈ range k, f i
  | 0 => rfl
  | k + 1 => by rw [sumRange, sum_range_succ, sumRange_eq_sum f k]

def anyRange (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => anyRange p k || p k

lemma anyRange_eq_true (p : ℕ → Bool) :
    ∀ k, anyRange p k = true ↔ ∃ i < k, p i = true
  | 0 => by simp [anyRange]
  | k + 1 => by
    rw [anyRange, Bool.or_eq_true, anyRange_eq_true p k]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨k, by omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases he : i = k
      · subst he; exact Or.inr hp
      · exact Or.inl ⟨i, by omega, hp⟩

def incDegs (C : List Edge) : Vec20 ℕ :=
  C.foldl (fun v e =>
    let v1 := v.set e.1 (v.get e.1 + 1)
    v1.set e.2 (v1.get e.2 + 1)) (Vec20.const 0)

def incCount (C : List Edge) (v : ℕ) : ℕ :=
  (C.filter fun e => e.1 == v || e.2 == v).length

lemma incDegs_foldl (acc : Vec20 ℕ) (C : List Edge) (n : ℕ) (hn : n ≤ 20)
    (hC : ∀ e ∈ C, e.1 < e.2 ∧ e.2 < n) {v : ℕ} (hv : v < n) :
    (C.foldl (fun m e =>
      let m1 := m.set e.1 (m.get e.1 + 1)
      m1.set e.2 (m1.get e.2 + 1)) acc).get v = acc.get v + incCount C v := by
  induction C generalizing acc with
  | nil => simp [incCount]
  | cons e C ih =>
    obtain ⟨a, b⟩ := e
    have hab := hC (a, b) List.mem_cons_self
    have htail : ∀ q ∈ C, q.1 < q.2 ∧ q.2 < n := fun q hq => hC q (List.mem_cons_of_mem _ hq)
    rw [List.foldl_cons, ih _ htail]
    have ha20 : a < 20 := by omega
    have hb20 : b < 20 := by omega
    have hv20 : v < 20 := by omega
    have hne : a ≠ b := by omega
    by_cases hva : a = v
    · subst hva
      have h1 : ((acc.set a (acc.get a + 1)).set b
          ((acc.set a (acc.get a + 1)).get b + 1)).get a = acc.get a + 1 := by
        rw [Vec20.get_set_ne _ hb20 hv20 hne.symm, Vec20.get_set_eq _ ha20]
      rw [h1]
      have hcnt : incCount ((a, b) :: C) a = incCount C a + 1 := by
        simp [incCount, Nat.add_comm]
      omega
    · by_cases hvb : b = v
      · subst hvb
        have h1 : ((acc.set a (acc.get a + 1)).set b
            ((acc.set a (acc.get a + 1)).get b + 1)).get b = acc.get b + 1 := by
          rw [Vec20.get_set_eq _ hb20, Vec20.get_set_ne _ ha20 hv20 hva]
        rw [h1]
        have hcnt : incCount ((a, b) :: C) b = incCount C b + 1 := by
          simp [incCount, Nat.add_comm]
        omega
      · have h1 : ((acc.set a (acc.get a + 1)).set b
            ((acc.set a (acc.get a + 1)).get b + 1)).get v = acc.get v := by
          rw [Vec20.get_set_ne _ hb20 hv20 hvb, Vec20.get_set_ne _ ha20 hv20 hva]
        rw [h1]
        have hcnt : incCount ((a, b) :: C) v = incCount C v := by
          simp [incCount, hva, hvb]
        omega

lemma get_incDegs (C : List Edge) {n v : ℕ} (hn : n ≤ 20)
    (hC : ∀ e ∈ C, e.1 < e.2 ∧ e.2 < n) (hv : v < n) :
    (incDegs C).get v = incCount C v := by
  rw [incDegs, incDegs_foldl (Vec20.const 0) C n hn hC hv, Vec20.get_const, Nat.zero_add]

lemma incCount_filter_le (C : List Edge) (p : Edge → Bool) (v : ℕ) :
    incCount (C.filter p) v ≤ incCount C v :=
  (List.filter_sublist.filter _).length_le

lemma sum_incCount (S : List Edge) (n : ℕ) (hS : ∀ e ∈ S, e.1 < e.2 ∧ e.2 < n) :
    ∑ v ∈ range n, incCount S v = 2 * S.length := by
  induction S with
  | nil => simp [incCount]
  | cons e S ih =>
    obtain ⟨a, b⟩ := e
    have hab := hS (a, b) List.mem_cons_self
    have htail : ∀ q ∈ S, q.1 < q.2 ∧ q.2 < n := fun q hq => hS q (List.mem_cons_of_mem _ hq)
    have hstep : ∀ v ∈ range n,
        incCount ((a, b) :: S) v =
          incCount S v + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      intro v _
      by_cases hva : v = a
      · have hne : v ≠ b := by omega
        rw [ite_eq_left hva, ite_eq_right hne]
        simp [incCount, hva, Nat.add_comm]
      · by_cases hvb : v = b
        · rw [ite_eq_right hva, ite_eq_left hvb]
          simp [incCount, hvb, Nat.add_comm]
        · rw [ite_eq_right hva, ite_eq_right hvb]
          have ha' : (a == v) = false := beq_false_of_ne (Ne.symm hva)
          have hb' : (b == v) = false := beq_false_of_ne (Ne.symm hvb)
          simp [incCount, ha', hb']
    rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, ih htail]
    have ha_mem : a ∈ range n := mem_range.mpr (by omega)
    have hb_mem : b ∈ range n := mem_range.mpr hab.2
    rw [sum_ite_eq' (range n) a (fun _ => 1), ite_eq_left ha_mem,
        sum_ite_eq' (range n) b (fun _ => 1), ite_eq_left hb_mem]
    simp only [List.length_cons]
    omega

def nbrList (S : List Edge) (v : ℕ) : List ℕ :=
  S.filterMap fun e => if e.1 = v then some e.2 else if e.2 = v then some e.1 else none

lemma nbrList_length (S : List Edge) (v : ℕ) : (nbrList S v).length = incCount S v := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    obtain ⟨a, b⟩ := e
    unfold nbrList incCount
    rw [List.filterMap_cons, List.filter_cons]
    by_cases ha : a = v
    · rw [ite_eq_left ha]
      have hcond : ((a == v || b == v) = true) := by simp [ha]
      rw [ite_eq_left hcond]
      simp only [List.length_cons]
      exact congrArg Nat.succ ih
    · rw [ite_eq_right ha]
      by_cases hb : b = v
      · rw [ite_eq_left hb]
        have hcond : ((a == v || b == v) = true) := by simp [hb]
        rw [ite_eq_left hcond]
        simp only [List.length_cons]
        exact congrArg Nat.succ ih
      · rw [ite_eq_right hb]
        have hcond : ¬ ((a == v || b == v) = true) := by simp [ha, hb]
        rw [ite_eq_right hcond]
        exact ih

lemma mem_nbrList {S : List Edge} {v w : ℕ} (hord : ∀ e ∈ S, e.1 < e.2) :
    w ∈ nbrList S v ↔ (v, w) ∈ S ∨ (w, v) ∈ S := by
  unfold nbrList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    by_cases ha : a = v
    · rw [ite_eq_left ha] at h
      have hbw : b = w := Option.some.inj h
      subst ha hbw
      exact Or.inl hab
    · rw [ite_eq_right ha] at h
      by_cases hb : b = v
      · rw [ite_eq_left hb] at h
        have haw : a = w := Option.some.inj h
        subst hb haw
        exact Or.inr hab
      · rw [ite_eq_right hb] at h
        cases h
  · rintro (h | h)
    · exact ⟨(v, w), h, by simp⟩
    · have hne : w ≠ v := by have := hord (w, v) h; omega
      exact ⟨(w, v), h, by simp [hne]⟩

lemma nbrList_nodup {S : List Edge} (hnd : S.Nodup) (hord : ∀ e ∈ S, e.1 < e.2) (v : ℕ) :
    (nbrList S v).Nodup := by
  induction S with
  | nil => simp [nbrList]
  | cons e S ih =>
    obtain ⟨a, b⟩ := e
    rw [List.nodup_cons] at hnd
    have hab : a < b := hord (a, b) List.mem_cons_self
    have htail : ∀ q ∈ S, q.1 < q.2 := fun q hq => hord q (List.mem_cons_of_mem _ hq)
    have ih' := ih hnd.2 htail
    by_cases ha : a = v
    · subst ha
      simp only [nbrList, List.filterMap_cons]
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih'⟩
      rcases (mem_nbrList htail).mp hmem with h1 | h2
      · exact hnd.1 h1
      · have := htail (b, a) h2; omega
    · by_cases hb : b = v
      · subst hb
        simp only [nbrList, List.filterMap_cons, ite_eq_right ha]
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih'⟩
        rcases (mem_nbrList htail).mp hmem with h1 | h2
        · have := htail (b, a) h1; omega
        · exact hnd.1 h2
      · simp only [nbrList, List.filterMap_cons, ite_eq_right ha, ite_eq_right hb]
        exact ih'

lemma length_filter_split {α : Type*} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter fun x => !p x).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hp : p x <;> simp [hp] <;> omega

def applyPreds (preds : List (ℕ × ℕ)) (md : Vec20 ℕ) : Vec20 ℕ :=
  preds.foldl (fun m q => m.set q.2 (min (m.get q.2) (m.get q.1))) md

def cheapAlive (r : ℕ) (A R : Graph) (p : Edge) : Bool :=
  Nat.blt (R.get p.1).len r && Nat.blt (R.get p.2).len r &&
    (A.get p.1).disjoint (A.get p.2) &&
    ((A.get p.1).mem p.2 || (Nat.blt (A.get p.1).len 4 && Nat.blt (A.get p.2).len 4))

def fProp (R : Graph) (p : Edge) : List Edge → (Graph → Bool) → Graph → Bool
  | [], k, A => k A
  | q :: L, k, A =>
    if fMet A p q then fProp R p L k A else
      let go (u v : ℕ) : Bool :=
        if fCanLink A R u v then fProp R p L k (A.link u v) else true
      go p.1 q.1 && go p.1 q.2 && go p.2 q.1 && go p.2 q.2

def fScan (r n : ℕ) (preds : List (ℕ × ℕ)) :
    ℕ → Graph → Graph → List Edge → List Edge → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, A, R, L, C =>
    let alive := C.filter (cheapAlive r A R)
    if Nat.blt (L.length + alive.length) 10 then true else
    let degc := incDegs alive
    let md0 := buildVec (fun v => min r ((R.get v).len + degc.get v)) n
    let md := applyPreds preds md0
    if anyRange (fun v => Nat.blt (md.get v) (R.get v).len) n then true else
    let cap (v : ℕ) : ℕ := md.get v - (R.get v).len
    let bCap := sumRange (fun v => min (cap v) (degc.get v)) n / 2
    let bStar :=
      sumRange (fun v => if Nat.blt (cap v) (degc.get v) then cap v else 0) n +
      (alive.filter (fun e =>
        Nat.ble (degc.get e.1) (cap e.1) && Nat.ble (degc.get e.2) (cap e.2))).length
    let madd := min alive.length (min bCap bStar)
    if Nat.blt (L.length + madd) 10 then true else
    match alive with
    | [] => Nat.ble (L.map (fPrice A)).sum 3850
    | p :: rest =>
      if Nat.ble madd 2 && Nat.ble ((L.map (fPrice A)).sum + 420 * madd) 3850 then true else
      fScan r n preds fuel A R L rest &&
        (if Nat.blt (R.get p.1).len (md.get p.1) &&
            Nat.blt (R.get p.2).len (md.get p.2) &&
            fCanLink A R p.1 p.2 then
           let R' := R.link p.1 p.2
           fProp R' p L (fun B => fScan r n preds fuel B R' (p :: L) rest) (A.link p.1 p.2)
         else true)

def CoversR (R : Graph) (L : List Edge) : Prop :=
  ∀ p ∈ L, (R.get p.1).mem p.2 = true ∧ (R.get p.2).mem p.1 = true

def ExactR (n : ℕ) (R : Graph) (L : List Edge) : Prop :=
  ∀ i j, i < n → (R.get i).mem j = true → (i, j) ∈ L ∨ (j, i) ∈ L

def OrderedCands (n : ℕ) (C : List Edge) : Prop :=
  C.Nodup ∧ ∀ p ∈ C, p.1 < p.2 ∧ p.2 < n

/-- Dense view of a `Model V r` on vertex indices `0 .. n - 1` (`n ≤ 20`). -/
structure DenseView (V : Type*) [DecidableEq V] (r n : ℕ) where
  hn : n ≤ 20
  hr : r ≤ 4
  M : Model V r
  f : ℕ → V
  inj : ∀ {i j}, i < n → j < n → f i = f j → i = j

namespace DenseView

variable {V : Type*} [DecidableEq V] {r n : ℕ} (d : DenseView V r n)

def Fits (A : Graph) (T : V → Finset V) : Prop :=
  ∀ ⦃i j⦄, i < n → (A.get i).mem j = true → j < n ∧ d.f j ∈ T (d.f i)

def Actual (T : V → Finset V) (p : Edge) : Prop :=
  p.1 < n ∧ p.2 < n ∧ d.f p.2 ∈ T (d.f p.1)

abbrev Marked (p : Edge) := d.Actual d.M.R p
abbrev Present (p : Edge) := d.Actual d.M.A p

def Holds (L : List Edge) : Prop := ∀ p ∈ L, d.Marked p

def Represents (L : List Edge) : Prop :=
  ∀ x y, y ∈ d.M.R x → ∃ p ∈ L,
    (d.f p.1 = x ∧ d.f p.2 = y) ∨ (d.f p.1 = y ∧ d.f p.2 = x)

def Sym (preds : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ preds, q.1 < n ∧ q.2 < n ∧ (d.M.R (d.f q.2)).card ≤ (d.M.R (d.f q.1)).card

variable {d} {A R : Graph} {T : V → Finset V} {a b x y : ℕ} {p : Edge}

lemma marked_present (h : d.Marked p) : d.Present p := ⟨h.1, h.2.1, d.M.sub h.2.2⟩

lemma Fits.bound (h : d.Fits A T) (hd : A.Nodup n) {i : ℕ} (hi : i < n) :
    (A.get i).len ≤ (T (d.f i)).card := by
  rw [← Row4.card_toFinset_eq_len (hd i hi)]
  apply card_le_card_of_injOn d.f
  · intro j hj
    exact (h hi ((Row4.mem_iff_toFinset _ _).mpr hj)).2
  · intro u hu v hv he
    exact d.inj (h hi ((Row4.mem_iff_toFinset _ _).mpr hu)).1
      (h hi ((Row4.mem_iff_toFinset _ _).mpr hv)).1 he

lemma Fits.room (h : d.Fits A T) (hd : A.Nodup n) (hp : d.Actual T (x, y))
    (hm : (A.get x).mem y = false) : (A.get x).len < (T (d.f x)).card := by
  rw [← Row4.card_toFinset_eq_len (hd x hp.1)]
  have sub : (A.get x).toFinset.image d.f ⊆ T (d.f x) :=
    image_subset_iff.mpr fun j hj => (h hp.1 ((Row4.mem_iff_toFinset _ _).mpr hj)).2
  have hnot : d.f y ∉ (A.get x).toFinset.image d.f := by
    intro hmem
    obtain ⟨z, hz, eq⟩ := mem_image.mp hmem
    have hzm := (Row4.mem_iff_toFinset _ _).mpr hz
    have hzy : z = y := d.inj (h hp.1 hzm).1 hp.2.1 eq
    subst hzy
    simp [hm] at hzm
  have hlt := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨_, hp.2.2, hnot⟩)
  rw [card_image_of_injOn fun u hu v hv he =>
    d.inj (h hp.1 ((Row4.mem_iff_toFinset _ _).mpr hu)).1
      (h hp.1 ((Row4.mem_iff_toFinset _ _).mpr hv)).1 he] at hlt
  exact hlt

lemma Fits.common (h : d.Fits A T) (hd : A.Nodup n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((A.get i).count fun z => (A.get j).mem z) ≤ (T (d.f i) ∩ T (d.f j)).card := by
  rw [← Row4.inter_card_eq_count (hd i hi)]
  apply card_le_card_of_injOn d.f
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(h hi ((Row4.mem_iff_toFinset _ _).mpr h1)).2,
      (h hj ((Row4.mem_iff_toFinset _ _).mpr h2)).2⟩
  · intro u hu v hv he
    exact d.inj (h hi ((Row4.mem_iff_toFinset _ _).mpr (mem_inter.mp hu).1)).1
      (h hi ((Row4.mem_iff_toFinset _ _).mpr (mem_inter.mp hv).1)).1 he

lemma Fits.hit_bound (h : d.Fits A d.M.A) (hd : A.Nodup n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    fHits A i j ≤ (hits d.M.A (d.f i) (d.f j)).card := by
  unfold fHits
  rw [Row4.count_eq_card (hd j hj)]
  apply card_le_card_of_injOn d.f
  · intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    have hzm := (Row4.mem_iff_toFinset _ _).mpr hz1
    obtain ⟨hzn, hza⟩ := h hj hzm
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq] at hz2
    refine mem_filter.mpr ⟨hza, fun he => hz2.1 (d.inj hzn hi he), ?_⟩
    exact hz2.2.trans (h.common hd hzn hi)
  · intro u hu v hv he
    exact d.inj (h hj ((Row4.mem_iff_toFinset _ _).mpr (mem_filter.mp hu).1)).1
      (h hj ((Row4.mem_iff_toFinset _ _).mpr (mem_filter.mp hv).1)).1 he

lemma Fits.side (h : d.Fits A d.M.A) (hd : A.Nodup n) (hr : d.Fits R d.M.R)
    (hp : d.Present (x, y)) (hn : (A.get x).mem y = false) (hn' : (A.get y).mem x = false) :
    fOpenSide A R x y = true := by
  unfold fOpenSide
  simp only [Bool.and_eq_true, Nat.blt_eq, Row4.all_iff, Bool.not_eq_true']
  refine ⟨(h.room hd hp hn).trans_le (d.M.four _), fun i hi => ?_⟩
  obtain ⟨hin, hia⟩ := h hp.1 hi
  have hne : d.f i ≠ d.f y := fun eq => by
    have hiy : i = y := d.inj hin hp.2.1 eq
    subst hiy
    simp [hn] at hi
  constructor
  · cases hry : (R.get y).mem i with
    | false => rfl
    | true =>
      exact (d.M.clean (hr hp.2.1 hry).2 (d.M.rev hp.2.2) (d.M.rev hia)).elim
  · rw [← Row4.inter_card_eq_count (hd i hin)]
    have hxmem : d.f x ∈ d.M.A (d.f i) ∩ d.M.A (d.f y) :=
      mem_inter.mpr ⟨d.M.rev hia, d.M.rev hp.2.2⟩
    have sub : ((A.get i).toFinset ∩ (A.get y).toFinset).image d.f ⊆
        d.M.A (d.f i) ∩ d.M.A (d.f y) := by
      apply image_subset_iff.mpr
      intro z hz
      obtain ⟨h1, h2⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨(h hin ((Row4.mem_iff_toFinset _ _).mpr h1)).2,
        (h hp.2.1 ((Row4.mem_iff_toFinset _ _).mpr h2)).2⟩
    have hnot : d.f x ∉ ((A.get i).toFinset ∩ (A.get y).toFinset).image d.f := by
      intro hmem
      obtain ⟨z, hz, eq⟩ := mem_image.mp hmem
      have hz2 := (Row4.mem_iff_toFinset _ _).mpr (mem_inter.mp hz).2
      have hzx : z = x := d.inj (h hp.2.1 hz2).1 hp.1 eq
      subst hzx
      simp [hn'] at hz2
    have hlt := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨_, hxmem, hnot⟩)
    rw [card_image_of_injOn fun u hu v hv he =>
      d.inj (h hin ((Row4.mem_iff_toFinset _ _).mpr (mem_inter.mp hu).1)).1
        (h hin ((Row4.mem_iff_toFinset _ _).mpr (mem_inter.mp hv).1)).1 he] at hlt
    exact hlt.trans_le (d.M.two hne)

lemma Fits.allow (h : d.Fits A d.M.A) (hd : A.Nodup n) (hm : A.Mirror n)
    (hr : d.Fits R d.M.R) (hp : d.Present (x, y)) : fCanLink A R x y = true := by
  unfold fCanLink
  cases hxy : (A.get x).mem y with
  | true => simp
  | false =>
    have hyx : (A.get y).mem x = false := by
      cases hy : (A.get y).mem x with
      | false => rfl
      | true =>
        have := hm y x hp.2.1 hp.1 hy
        simp [hxy] at this
    simp [h.side hd hr hp hxy hyx,
      h.side hd hr ⟨hp.2.1, hp.1, d.M.rev hp.2.2⟩ hyx hxy]

lemma mem_link_iff {G : Graph} (hd : G.Nodup n) (h : d.Fits G T)
    (hs : ∀ {u v}, v ∈ T u → u ∈ T v) (hcap : ∀ u, (T u).card ≤ 4)
    (hp : d.Actual T (x, y)) {i j : ℕ} (hi : i < n) :
    ((G.link x y).get i).mem j = true ↔
      (i = x ∧ j = y) ∨ (i = y ∧ j = x) ∨ (G.get i).mem j = true := by
  have hx20 : x < 20 := by have := hp.1; have := d.hn; omega
  have hy20 : y < 20 := by have := hp.2.1; have := d.hn; omega
  have hi20 : i < 20 := by have := d.hn; omega
  have hlx : (G.get x).len < 4 ∨ (G.get x).mem y = true := by
    by_cases hxy : (G.get x).mem y = true
    · exact Or.inr hxy
    · exact Or.inl ((h.room hd hp (Bool.eq_false_iff.mpr hxy)).trans_le (hcap _))
  have hp' : d.Actual T (y, x) := ⟨hp.2.1, hp.1, hs hp.2.2⟩
  have hly : (G.get y).len < 4 ∨ (G.get y).mem x = true := by
    by_cases hyx : (G.get y).mem x = true
    · exact Or.inr hyx
    · exact Or.inl ((h.room hd hp' (Bool.eq_false_iff.mpr hyx)).trans_le (hcap _))
  unfold Graph.link
  by_cases hiy : i = y
  · subst hiy
    rw [Vec20.get_set_eq _ hy20]
    by_cases hxy : x = i
    · subst hxy
      rw [Vec20.get_set_eq _ hx20]
      have hl2 : ((G.get x).add x).len < 4 ∨ ((G.get x).add x).mem x = true :=
        Or.inr ((Row4.mem_add hlx x).mpr (Or.inl rfl))
      rw [Row4.mem_add hl2, Row4.mem_add hlx]
      tauto
    · rw [Vec20.get_set_ne _ hx20 hy20 hxy, Row4.mem_add hly]
      constructor
      · rintro (rfl | hj)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr hj)
      · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | hj)
        · exact (hxy h1.symm).elim
        · exact Or.inl rfl
        · exact Or.inr hj
  · rw [Vec20.get_set_ne _ hy20 hi20 (Ne.symm hiy)]
    by_cases hix : i = x
    · subst hix
      rw [Vec20.get_set_eq _ hx20, Row4.mem_add hlx]
      constructor
      · rintro (rfl | hj)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr hj)
      · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | hj)
        · exact Or.inl rfl
        · exact (hiy h1).elim
        · exact Or.inr hj
    · rw [Vec20.get_set_ne _ hx20 hi20 (Ne.symm hix)]
      constructor
      · exact fun hj => Or.inr (Or.inr hj)
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | hj)
        · exact (hix h1).elim
        · exact (hiy h1).elim
        · exact hj

lemma Fits.linked_all (h : d.Fits A T) (hd : A.Nodup n) (hm : A.Mirror n)
    (hs : ∀ {u v}, v ∈ T u → u ∈ T v) (hcap : ∀ u, (T u).card ≤ 4)
    (hp : d.Actual T (x, y)) :
    d.Fits (A.link x y) T ∧ (A.link x y).Nodup n ∧ (A.link x y).Mirror n := by
  have hx20 : x < 20 := by have := hp.1; have := d.hn; omega
  have hy20 : y < 20 := by have := hp.2.1; have := d.hn; omega
  have hlx : (A.get x).len < 4 ∨ (A.get x).mem y = true := by
    by_cases hxy : (A.get x).mem y = true
    · exact Or.inr hxy
    · exact Or.inl ((h.room hd hp (Bool.eq_false_iff.mpr hxy)).trans_le (hcap _))
  have hp' : d.Actual T (y, x) := ⟨hp.2.1, hp.1, hs hp.2.2⟩
  have hly : (A.get y).len < 4 ∨ (A.get y).mem x = true := by
    by_cases hyx : (A.get y).mem x = true
    · exact Or.inr hyx
    · exact Or.inl ((h.room hd hp' (Bool.eq_false_iff.mpr hyx)).trans_le (hcap _))
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hij
    rcases (mem_link_iff hd h hs hcap hp hi).mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · exact ⟨hp.2.1, hp.2.2⟩
    · exact ⟨hp.1, hs hp.2.2⟩
    · exact h hi h0
  · intro i hi
    have hi20 : i < 20 := by have := d.hn; omega
    unfold Graph.link
    by_cases hiy : i = y
    · subst hiy
      rw [Vec20.get_set_eq _ hy20]
      by_cases hxy : x = i
      · subst hxy
        rw [Vec20.get_set_eq _ hx20]
        have hl2 : ((A.get x).add x).len < 4 ∨ ((A.get x).add x).mem x = true :=
          Or.inr ((Row4.mem_add hlx x).mpr (Or.inl rfl))
        exact Row4.add_nodup (Row4.add_nodup (hd x hi) hlx) hl2
      · rw [Vec20.get_set_ne _ hx20 hy20 hxy]
        exact Row4.add_nodup (hd i hi) hly
    · rw [Vec20.get_set_ne _ hy20 hi20 (Ne.symm hiy)]
      by_cases hix : i = x
      · subst hix
        rw [Vec20.get_set_eq _ hx20]
        exact Row4.add_nodup (hd i hi) hlx
      · rw [Vec20.get_set_ne _ hx20 hi20 (Ne.symm hix)]
        exact hd i hi
  · intro i j hi hj hij
    rw [mem_link_iff hd h hs hcap hp hj]
    rcases (mem_link_iff hd h hs hcap hp hi).mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (hm i j hi hj h0))

lemma mem_link_of_mem {G : Graph} (hd : G.Nodup n) (h : d.Fits G T)
    (hs : ∀ {u v}, v ∈ T u → u ∈ T v) (hcap : ∀ u, (T u).card ≤ 4)
    (hp : d.Actual T (x, y)) {i j : ℕ} (hi : i < n) (hij : (G.get i).mem j = true) :
    ((G.link x y).get i).mem j = true :=
  (mem_link_iff hd h hs hcap hp hi).mpr (Or.inr (Or.inr hij))

lemma mem_link_self {G : Graph} (hd : G.Nodup n) (h : d.Fits G T)
    (hs : ∀ {u v}, v ∈ T u → u ∈ T v) (hcap : ∀ u, (T u).card ≤ 4)
    (hp : d.Actual T (x, y)) :
    ((G.link x y).get x).mem y = true ∧ ((G.link x y).get y).mem x = true :=
  ⟨(mem_link_iff hd h hs hcap hp hp.1).mpr (Or.inl ⟨rfl, rfl⟩),
   (mem_link_iff hd h hs hcap hp hp.2.1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

lemma exactR_link {G : Graph} {L : List Edge} (hd : G.Nodup n) (h : d.Fits G T)
    (hs : ∀ {u v}, v ∈ T u → u ∈ T v) (hcap : ∀ u, (T u).card ≤ 4)
    (hex : ExactR n G L) (hp : d.Actual T p) :
    ExactR n (G.link p.1 p.2) (p :: L) := by
  intro i j hi hij
  rcases (mem_link_iff hd h hs hcap hp hi).mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
  · exact Or.inl List.mem_cons_self
  · exact Or.inr List.mem_cons_self
  · exact (hex i j hi h0).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

lemma build_ok (hs : ∀ {u v}, v ∈ T u → u ∈ T v) (hcap : ∀ u, (T u).card ≤ 4)
    {L : List Edge} (hl : ∀ p ∈ L, d.Actual T p) :
    d.Fits (Graph.build L) T ∧ (Graph.build L).Nodup n ∧ (Graph.build L).Mirror n ∧
      CoversR (Graph.build L) L ∧ ExactR n (Graph.build L) L := by
  have aux (G : Graph) (hf : d.Fits G T) (hd : G.Nodup n) (hm : G.Mirror n)
      (M : List Edge) (hM : ∀ p ∈ M, d.Actual T p)
      (P : List Edge) (hPb : ∀ q ∈ P, q.1 < n ∧ q.2 < n)
      (hP : CoversR G P) (hEx : ExactR n G P) :
      let G' := M.foldl (fun g e => g.link e.1 e.2) G
      d.Fits G' T ∧ G'.Nodup n ∧ G'.Mirror n ∧ CoversR G' (P ++ M) ∧ ExactR n G' (P ++ M) := by
    induction M generalizing G P with
    | nil =>
      simpa using ⟨hf, hd, hm, hP, hEx⟩
    | cons e M ih =>
      have he := hM e List.mem_cons_self
      have htail : ∀ q ∈ M, d.Actual T q := fun q hq => hM q (List.mem_cons_of_mem _ hq)
      obtain ⟨hf', hd', hm'⟩ := hf.linked_all hd hm hs hcap he
      have hPb' : ∀ q ∈ e :: P, q.1 < n ∧ q.2 < n := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨he.1, he.2.1⟩
        · exact hPb q hq
      have hcov' : CoversR (G.link e.1 e.2) (e :: P) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact mem_link_self hd hf hs hcap he
        · obtain ⟨h1, h2⟩ := hP q hq
          obtain ⟨hq1, hq2⟩ := hPb q hq
          exact ⟨mem_link_of_mem hd hf hs hcap he hq1 h1,
            mem_link_of_mem hd hf hs hcap he hq2 h2⟩
      have hex' : ExactR n (G.link e.1 e.2) (e :: P) :=
        exactR_link hd hf hs hcap hEx he
      obtain ⟨hf'', hd'', hm'', hcov'', hex''⟩ :=
        ih (G.link e.1 e.2) hf' hd' hm' htail (e :: P) hPb' hcov' hex'
      refine ⟨hf'', hd'', hm'', fun q hq => hcov'' q ?_, fun i j hi hij => ?_⟩
      · simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto
      · rcases hex'' i j hi hij with h1 | h2
        · left; simp only [List.mem_append, List.mem_cons] at h1 ⊢; tauto
        · right; simp only [List.mem_append, List.mem_cons] at h2 ⊢; tauto
  have hempty_f : d.Fits Graph.empty T := by
    intro i j _ hij
    unfold Graph.empty at hij
    rw [Vec20.get_const] at hij
    simp [Row4.mem] at hij
  have hempty_nd : Graph.empty.Nodup n := fun i _ => by
    unfold Graph.empty
    rw [Vec20.get_const]
    exact List.nodup_nil
  have hempty_m : Graph.empty.Mirror n := fun i j _ _ hij => by
    unfold Graph.empty at hij
    rw [Vec20.get_const] at hij
    simp [Row4.mem] at hij
  have hempty_ex : ExactR n Graph.empty [] := fun i j _ hij => by
    unfold Graph.empty at hij
    rw [Vec20.get_const] at hij
    simp [Row4.mem] at hij
  simpa [Graph.build] using aux Graph.empty hempty_f hempty_nd hempty_m L hl []
    (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim) hempty_ex

lemma cheapAlive_of_marked (hfA : d.Fits A d.M.A) (hdA : A.Nodup n) (hmA : A.Mirror n)
    (hfR : d.Fits R d.M.R) (hdR : R.Nodup n) (hmR : R.Mirror n)
    (hp : d.Marked p) (hnot : (R.get p.1).mem p.2 = false) :
    cheapAlive r A R p = true := by
  have hnot' : (R.get p.2).mem p.1 = false := by
    cases h : (R.get p.2).mem p.1 with
    | false => rfl
    | true =>
      have := hmR p.2 p.1 hp.2.1 hp.1 h
      simp [hnot] at this
  have h1 : (R.get p.1).len < r := (hfR.room hdR hp hnot).trans_le (d.M.cap _)
  have h2 : (R.get p.2).len < r :=
    (hfR.room hdR ⟨hp.2.1, hp.1, d.M.flip hp.2.2⟩ hnot').trans_le (d.M.cap _)
  have hdisj : (A.get p.1).disjoint (A.get p.2) = true := by
    rw [Row4.disjoint_iff]
    intro z hz
    cases h2z : (A.get p.2).mem z with
    | false => rfl
    | true =>
      exact (d.M.clean hp.2.2 (hfA hp.1 hz).2 (hfA hp.2.1 h2z).2).elim
  have h4 : (A.get p.1).mem p.2 = true ∨ ((A.get p.1).len < 4 ∧ (A.get p.2).len < 4) := by
    cases hA : (A.get p.1).mem p.2 with
    | true => exact Or.inl rfl
    | false =>
      have hA' : (A.get p.2).mem p.1 = false := by
        cases h : (A.get p.2).mem p.1 with
        | false => rfl
        | true =>
          have := hmA p.2 p.1 hp.2.1 hp.1 h
          simp [hA] at this
      exact Or.inr ⟨(hfA.room hdA (marked_present hp) hA).trans_le (d.M.four _),
        (hfA.room hdA ⟨hp.2.1, hp.1, d.M.rev (d.M.sub hp.2.2)⟩ hA').trans_le (d.M.four _)⟩
  unfold cheapAlive
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq]
  exact ⟨⟨⟨h1, h2⟩, hdisj⟩, h4⟩

lemma card_R_le_len_add_degc {L C : List Edge} (hL : d.Holds L) (hcov : CoversR R L)
    (hord : OrderedCands n C) (hrep : d.Represents (L ++ C))
    {v : ℕ} (hv : v < n) :
    (d.M.R (d.f v)).card ≤ (R.get v).len + incCount C v := by
  have hsub : d.M.R (d.f v) ⊆
      (R.get v).toFinset.image d.f ∪ (nbrList C v).toFinset.image d.f := by
    intro y hy
    obtain ⟨p, hp, he⟩ := hrep (d.f v) y hy
    rcases List.mem_append.mp hp with hpL | hpC
    · apply mem_union_left
      have hpm := hL p hpL
      obtain ⟨h1, h2⟩ := hcov p hpL
      rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hv1 : p.1 = v := d.inj hpm.1 hv e1
        subst hv1
        exact mem_image.mpr ⟨p.2, (Row4.mem_iff_toFinset _ _).mp h1, e2⟩
      · have hv2 : p.2 = v := d.inj hpm.2.1 hv e2
        subst hv2
        exact mem_image.mpr ⟨p.1, (Row4.mem_iff_toFinset _ _).mp h2, e1⟩
    · apply mem_union_right
      have hpb := hord.2 p hpC
      have hordC : ∀ e ∈ C, e.1 < e.2 := fun e he => (hord.2 e he).1
      rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hv1 : p.1 = v := d.inj (by omega) hv e1
        subst hv1
        exact mem_image.mpr ⟨p.2, List.mem_toFinset.mpr ((mem_nbrList hordC).mpr (Or.inl hpC)), e2⟩
      · have hv2 : p.2 = v := d.inj hpb.2 hv e2
        subst hv2
        exact mem_image.mpr ⟨p.1, List.mem_toFinset.mpr ((mem_nbrList hordC).mpr (Or.inr hpC)), e1⟩
  calc (d.M.R (d.f v)).card
      ≤ ((R.get v).toFinset.image d.f ∪ (nbrList C v).toFinset.image d.f).card := card_le_card hsub
    _ ≤ ((R.get v).toFinset.image d.f).card + ((nbrList C v).toFinset.image d.f).card :=
        card_union_le _ _
    _ ≤ (R.get v).toFinset.card + (nbrList C v).toFinset.card :=
        Nat.add_le_add card_image_le card_image_le
    _ ≤ (R.get v).len + incCount C v := by
        have h1 : (R.get v).toFinset.card ≤ (R.get v).len := by
          rw [Row4.len_eq_length, Row4.toFinset]; exact List.toFinset_card_le _
        have h2 : (nbrList C v).toFinset.card ≤ incCount C v := by
          rw [← nbrList_length C v]; exact List.toFinset_card_le _
        exact Nat.add_le_add h1 h2

lemma applyPreds_ge {preds : List (ℕ × ℕ)} (hsym : d.Sym preds) {md : Vec20 ℕ}
    (hmd : ∀ v < n, (d.M.R (d.f v)).card ≤ md.get v) :
    ∀ v < n, (d.M.R (d.f v)).card ≤ (applyPreds preds md).get v := by
  induction preds generalizing md with
  | nil => exact hmd
  | cons q preds ih =>
    have hq := hsym q List.mem_cons_self
    have htail : d.Sym preds := fun p hp => hsym p (List.mem_cons_of_mem _ hp)
    apply ih htail
    intro v hv
    by_cases he : v = q.2
    · subst he
      rw [Vec20.get_set_eq _ (by have := d.hn; omega)]
      exact le_min (hmd q.2 hq.2.1) (hq.2.2.trans (hmd q.1 hq.1))
    · rw [Vec20.get_set_ne _ (by have := d.hn; omega) (by have := d.hn; omega) (Ne.symm he)]
      exact hmd v hv

lemma len_add_incCount_le_card (hfR : d.Fits R d.M.R) (hdR : R.Nodup n) (hmR : R.Mirror n)
    {S : List Edge} (hord : OrderedCands n S) (hS : d.Holds S)
    (hnew : ∀ p ∈ S, (R.get p.1).mem p.2 = false) {v : ℕ} (hv : v < n) :
    (R.get v).len + incCount S v ≤ (d.M.R (d.f v)).card := by
  have hordS : ∀ e ∈ S, e.1 < e.2 := fun e he => (hord.2 e he).1
  have hdisj : Disjoint (R.get v).toFinset (nbrList S v).toFinset := by
    rw [disjoint_left]
    intro w hwR hwS
    have hm1 := (Row4.mem_iff_toFinset _ _).mpr hwR
    rcases (mem_nbrList hordS).mp (List.mem_toFinset.mp hwS) with h1 | h2
    · simp [hnew (v, w) h1] at hm1
    · have hwlt : w < n := (hS (w, v) h2).1
      have hm2 := hmR v w hv hwlt hm1
      simp [hnew (w, v) h2] at hm2
  have hsub : ((R.get v).toFinset ∪ (nbrList S v).toFinset).image d.f ⊆ d.M.R (d.f v) := by
    apply image_subset_iff.mpr
    intro w hw
    rcases mem_union.mp hw with hwR | hwS
    · exact (hfR hv ((Row4.mem_iff_toFinset _ _).mpr hwR)).2
    · rcases (mem_nbrList hordS).mp (List.mem_toFinset.mp hwS) with h1 | h2
      · exact (hS (v, w) h1).2.2
      · exact d.M.flip (hS (w, v) h2).2.2
  have hinj : Set.InjOn d.f (((R.get v).toFinset ∪ (nbrList S v).toFinset : Finset ℕ) : Set ℕ) := by
    have hlt : ∀ w ∈ (R.get v).toFinset ∪ (nbrList S v).toFinset, w < n := by
      intro w hw
      rcases mem_union.mp hw with hwR | hwS
      · exact (hfR hv ((Row4.mem_iff_toFinset _ _).mpr hwR)).1
      · rcases (mem_nbrList hordS).mp (List.mem_toFinset.mp hwS) with h1 | h2
        · exact (hS (v, w) h1).2.1
        · exact (hS (w, v) h2).1
    exact fun u hu w hw he => d.inj (hlt u hu) (hlt w hw) he
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, card_union_of_disjoint hdisj,
      Row4.card_toFinset_eq_len (hdR v hv),
      List.toFinset_card_of_nodup (nbrList_nodup hord.1 hordS v), nbrList_length] at hc
  exact hc

lemma star_bound_aux {alive S : List Edge} (hsub : S.Sublist alive)
    (hord : ∀ e ∈ alive, e.1 < e.2 ∧ e.2 < n) (cap : ℕ → ℕ)
    (hinc : ∀ v < n, incCount S v ≤ cap v) :
    S.length ≤
      (∑ v ∈ range n, if cap v < incCount alive v then cap v else 0) +
      (alive.filter fun e =>
        Nat.ble (incCount alive e.1) (cap e.1) &&
          Nat.ble (incCount alive e.2) (cap e.2)).length := by
  let isHeavy (v : ℕ) : Bool := Nat.blt (cap v) (incCount alive v)
  let hitHeavy (e : Edge) : Bool := isHeavy e.1 || isHeavy e.2
  let S1 := S.filter hitHeavy
  let S2 := S.filter (fun e => !hitHeavy e)
  have hsplit : S.length = S1.length + S2.length := length_filter_split S hitHeavy
  have hS2 : S2.length ≤
      (alive.filter fun e =>
        Nat.ble (incCount alive e.1) (cap e.1) &&
          Nat.ble (incCount alive e.2) (cap e.2)).length := by
    have hfn : (fun e : Edge => !hitHeavy e) =
        (fun e => Nat.ble (incCount alive e.1) (cap e.1) &&
          Nat.ble (incCount alive e.2) (cap e.2)) := by
      funext e
      simp only [hitHeavy, isHeavy, Bool.not_or]
      have h1 : (!Nat.blt (cap e.1) (incCount alive e.1)) =
          Nat.ble (incCount alive e.1) (cap e.1) := by
        cases h : Nat.blt (cap e.1) (incCount alive e.1) <;>
          cases k : Nat.ble (incCount alive e.1) (cap e.1)
        · rw [Bool.eq_false_iff] at h k
          have h' : ¬ cap e.1 < incCount alive e.1 := fun ht => h (Nat.blt_eq.mpr ht)
          have k' : ¬ incCount alive e.1 ≤ cap e.1 := fun ht => k (Nat.ble_eq.mpr ht)
          omega
        · rfl
        · rfl
        · have h' := Nat.blt_eq.mp h
          have k' := Nat.ble_eq.mp k
          omega
      have h2 : (!Nat.blt (cap e.2) (incCount alive e.2)) =
          Nat.ble (incCount alive e.2) (cap e.2) := by
        cases h : Nat.blt (cap e.2) (incCount alive e.2) <;>
          cases k : Nat.ble (incCount alive e.2) (cap e.2)
        · rw [Bool.eq_false_iff] at h k
          have h' : ¬ cap e.2 < incCount alive e.2 := fun ht => h (Nat.blt_eq.mpr ht)
          have k' : ¬ incCount alive e.2 ≤ cap e.2 := fun ht => k (Nat.ble_eq.mpr ht)
          omega
        · rfl
        · rfl
        · have h' := Nat.blt_eq.mp h
          have k' := Nat.ble_eq.mp k
          omega
      rw [h1, h2]
    rw [show S2 = S.filter (fun e => !hitHeavy e) from rfl, hfn]
    exact (hsub.filter _).length_le
  have hS1_sum : S1.length ≤ ∑ v ∈ range n, if cap v < incCount alive v then incCount S1 v else 0 := by
    have hS1_mem : ∀ e ∈ S1, e.1 < e.2 ∧ e.2 < n ∧
        (cap e.1 < incCount alive e.1 ∨ cap e.2 < incCount alive e.2) := by
      intro e he
      obtain ⟨heS, heH⟩ := List.mem_filter.mp he
      have hb := hord e (hsub.subset heS)
      simp only [hitHeavy, isHeavy, Bool.or_eq_true, Nat.blt_eq] at heH
      exact ⟨hb.1, hb.2, heH⟩
    clear hsplit hS2 hsub hinc
    generalize hS1_eq : S1 = U at hS1_mem ⊢
    clear hS1_eq
    induction U with
    | nil => simp
    | cons e T ih =>
      obtain ⟨a, b⟩ := e
      have he := hS1_mem (a, b) List.mem_cons_self
      have hT : ∀ q ∈ T, q.1 < q.2 ∧ q.2 < n ∧
          (cap q.1 < incCount alive q.1 ∨ cap q.2 < incCount alive q.2) :=
        fun q hq => hS1_mem q (List.mem_cons_of_mem _ hq)
      have hincT : ∀ v ∈ range n, incCount T v ≤ incCount ((a, b) :: T) v := fun v _ => by
        simp only [incCount, List.filter_cons]
        cases (a == v || b == v) <;> simp
      have hpick : ∃ w ∈ range n, cap w < incCount alive w ∧
          incCount T w + 1 ≤ incCount ((a, b) :: T) w := by
        rcases he.2.2 with ha | hb
        · exact ⟨a, mem_range.mpr (by omega), ha, by simp [incCount]⟩
        · exact ⟨b, mem_range.mpr he.2.1, hb, by simp [incCount]⟩
      obtain ⟨w, hw, hwh, hwi⟩ := hpick
      have hstep : (∑ v ∈ range n, if cap v < incCount alive v then incCount T v else 0) + 1 ≤
          ∑ v ∈ range n, if cap v < incCount alive v then incCount ((a, b) :: T) v else 0 := by
        rw [← add_sum_erase _ _ hw, ← add_sum_erase _ _ hw, ite_eq_left hwh, ite_eq_left hwh]
        have hrest : ∑ v ∈ (range n).erase w, (if cap v < incCount alive v then incCount T v else 0) ≤
            ∑ v ∈ (range n).erase w, (if cap v < incCount alive v then incCount ((a, b) :: T) v else 0) := by
          apply sum_le_sum
          intro v hv
          by_cases hhv : cap v < incCount alive v
          · rw [ite_eq_left hhv, ite_eq_left hhv]
            exact hincT v (mem_of_mem_erase hv)
          · rw [ite_eq_right hhv, ite_eq_right hhv]
        omega
      have := ih hT
      simp only [List.length_cons]
      omega
  have hS1_cap : (∑ v ∈ range n, if cap v < incCount alive v then incCount S1 v else 0) ≤
      ∑ v ∈ range n, if cap v < incCount alive v then cap v else 0 := by
    apply sum_le_sum
    intro v hv
    by_cases hhv : cap v < incCount alive v
    · rw [ite_eq_left hhv, ite_eq_left hhv]
      exact (incCount_filter_le S hitHeavy v).trans (hinc v (mem_range.mp hv))
    · rw [ite_eq_right hhv, ite_eq_right hhv]
  omega

lemma fProp_ok {k : Graph → Bool} {L : List Edge} (hfR : d.Fits R d.M.R)
    (hp : d.Marked p) (hl : d.Holds L)
    (hk : ∀ B, d.Fits B d.M.A → B.Nodup n → B.Mirror n → k B = false)
    (hfA : d.Fits A d.M.A) (hdA : A.Nodup n) (hmA : A.Mirror n) :
    fProp R p L k A = false := by
  induction L generalizing A with
  | nil => exact hk A hfA hdA hmA
  | cons q L ih =>
    have hq := hl q List.mem_cons_self
    have htail : d.Holds L := fun e he => hl e (List.mem_cons_of_mem _ he)
    change (if fMet A p q then fProp R p L k A else
      (if fCanLink A R p.1 q.1 then fProp R p L k (A.link p.1 q.1) else true) &&
      (if fCanLink A R p.1 q.2 then fProp R p L k (A.link p.1 q.2) else true) &&
      (if fCanLink A R p.2 q.1 then fProp R p L k (A.link p.2 q.1) else true) &&
      (if fCanLink A R p.2 q.2 then fProp R p L k (A.link p.2 q.2) else true)) = false
    cases hmet : fMet A p q with
    | true =>
      rw [ite_eq_left (by simp)]
      exact ih htail hfA hdA hmA
    | false =>
      rw [ite_eq_right (by simp)]
      have go_false : ∀ u v, d.Present (u, v) →
          (if fCanLink A R u v then fProp R p L k (A.link u v) else true) = false := by
        intro u v huv
        rw [ite_eq_left (hfA.allow hdA hmA hfR huv)]
        obtain ⟨hf', hd', hm'⟩ := hfA.linked_all hdA hmA d.M.rev d.M.four huv
        exact ih htail hf' hd' hm'
      rcases d.M.meet hp.2.2 hq.2.2 with hx | hx | hx | hx
      · simp only [go_false p.1 q.1 ⟨hp.1, hq.1, hx⟩, Bool.false_and]
      · simp only [go_false p.1 q.2 ⟨hp.1, hq.2.1, hx⟩, Bool.and_false, Bool.false_and]
      · simp only [go_false p.2 q.1 ⟨hp.2.1, hq.1, hx⟩, Bool.and_false, Bool.false_and]
      · simp only [go_false p.2 q.2 ⟨hp.2.1, hq.2.1, hx⟩, Bool.and_false]

lemma total_le_prices {L : List Edge} (hfA : d.Fits A d.M.A) (hdA : A.Nodup n) (hl : d.Holds L) :
    Tree.total d.M.w (L.map fun p => (d.f p.1, d.f p.2)) ≤ (L.map (fPrice A)).sum := by
  induction L with
  | nil => exact le_rfl
  | cons p L ih =>
    have hp := hl p List.mem_cons_self
    have hle := hfA.hit_bound hdA hp.1 hp.2.1
    exact Nat.add_le_add
      ((d.M.pay hp.2.2).trans (Nat.div_le_div_left (Nat.add_le_add_left hle 6) (by omega)))
      (ih fun e he => hl e (List.mem_cons_of_mem _ he))

lemma total_le_420 {S : List Edge} (hS : d.Holds S) :
    Tree.total d.M.w (S.map fun p => (d.f p.1, d.f p.2)) ≤ 420 * S.length := by
  induction S with
  | nil => simp [Tree.total]
  | cons p S ih =>
    have hp := hS p List.mem_cons_self
    have h1 : d.M.w (d.f p.1) (d.f p.2) ≤ 420 :=
      (d.M.pay hp.2.2).trans (Nat.div_le_div_left
        (by omega : 6 ≤ 6 + (hits d.M.A (d.f p.1) (d.f p.2)).card) (by omega))
    have h2 := ih fun e he => hS e (List.mem_cons_of_mem _ he)
    simp only [Tree.total, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    omega

lemma covers_bad {L : List Edge} (hrep : d.Represents L) :
    10 ≤ L.length ∧ 3850 < Tree.total d.M.w (L.map fun p => (d.f p.1, d.f p.2)) := by
  let g := fun p : Edge => (d.f p.1, d.f p.2)
  have hm : Covers d.M.R (L.map g) := by
    intro i j hij
    obtain ⟨p, hp, hp'⟩ := hrep i j hij
    rcases hp' with he | he
    · exact Or.inl (List.mem_map.mpr ⟨p, hp, Prod.ext he.1 he.2⟩)
    · exact Or.inr (List.mem_map.mpr ⟨p, hp, Prod.ext he.1 he.2⟩)
  obtain ⟨hs, hw⟩ := d.M.bad _ hm
  rw [List.length_map] at hs
  exact ⟨hs, hw⟩

theorem fScan_ok {preds : List (ℕ × ℕ)} (hsym : d.Sym preds) :
    ∀ {fuel : ℕ} {A R : Graph} {L C : List Edge},
      C.length < fuel →
      d.Fits A d.M.A → A.Nodup n → A.Mirror n →
      d.Fits R d.M.R → R.Nodup n → R.Mirror n →
      d.Holds L → CoversR R L → ExactR n R L →
      OrderedCands n C → d.Represents (L ++ C) →
      fScan r n preds fuel A R L C = false
  | 0, _, _, _, _, hfuel, _, _, _, _, _, _, _, _, _, _, _ => (Nat.not_lt_zero _ hfuel).elim
  | fuel + 1, A, R, L, C, hfuel, hfA, hdA, hmA, hfR, hdR, hmR, hL, hcov, hex, hord, hrep => by
    classical
    unfold fScan
    dsimp only
    let alive := C.filter (cheapAlive r A R)
    have hsub_alive : alive.Sublist C := List.filter_sublist
    have hord_alive : OrderedCands n alive :=
      ⟨hord.1.sublist hsub_alive, fun e he => hord.2 e (hsub_alive.subset he)⟩
    have hrep_alive : d.Represents (L ++ alive) := by
      intro x y hy
      obtain ⟨e, he, hxy⟩ := hrep x y hy
      rcases List.mem_append.mp he with heL | heC
      · exact ⟨e, List.mem_append_left _ heL, hxy⟩
      · have heb := hord.2 e heC
        have heM : d.Marked e := by
          refine ⟨by omega, heb.2, ?_⟩
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy
          · exact d.M.flip hy
        cases hR : (R.get e.1).mem e.2 with
        | false =>
          have hal : e ∈ alive := List.mem_filter.mpr
            ⟨heC, cheapAlive_of_marked hfA hdA hmA hfR hdR hmR heM hR⟩
          exact ⟨e, List.mem_append_right _ hal, hxy⟩
        | true =>
          rcases hex e.1 e.2 heM.1 hR with h1 | h2
          · exact ⟨e, List.mem_append_left _ h1, hxy⟩
          · exact ⟨(e.2, e.1), List.mem_append_left _ h2,
              hxy.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
    have hlen_alive : 10 ≤ L.length + alive.length := by
      have := (covers_bad hrep_alive).1
      rw [List.length_append] at this
      exact this
    have h1_not : ¬ Nat.blt (L.length + alive.length) 10 = true := by
      intro h; rw [Nat.blt_eq] at h; omega
    rw [ite_eq_right h1_not]
    let degc := incDegs alive
    let md0 := buildVec (fun v => min r ((R.get v).len + degc.get v)) n
    let md := applyPreds preds md0
    have hdegc : ∀ v < n, degc.get v = incCount alive v :=
      fun v hv => get_incDegs alive d.hn hord_alive.2 hv
    have hmd0 : ∀ v < n, (d.M.R (d.f v)).card ≤ md0.get v := by
      intro v hv
      rw [get_buildVec _ d.hn hv, hdegc v hv]
      exact le_min (d.M.cap _) (card_R_le_len_add_degc hL hcov hord_alive hrep_alive hv)
    have hmd : ∀ v < n, (d.M.R (d.f v)).card ≤ md.get v :=
      applyPreds_ge hsym hmd0
    have hany_not : ¬ anyRange (fun v => Nat.blt (md.get v) (R.get v).len) n = true := by
      intro h
      rw [anyRange_eq_true] at h
      obtain ⟨v, hv, hlt⟩ := h
      rw [Nat.blt_eq] at hlt
      have := (hfR.bound hdR hv).trans (hmd v hv)
      omega
    rw [ite_eq_right hany_not]
    let S := alive.filter fun e => decide (d.Marked e ∧ (R.get e.1).mem e.2 = false)
    have hsubS : S.Sublist alive := List.filter_sublist
    have hordS : OrderedCands n S :=
      ⟨hord_alive.1.sublist hsubS, fun e he => hord_alive.2 e (hsubS.subset he)⟩
    have hS_holds : d.Holds S := fun e he =>
      (of_decide_eq_true (List.mem_filter.mp he).2).1
    have hS_new : ∀ e ∈ S, (R.get e.1).mem e.2 = false := fun e he =>
      (of_decide_eq_true (List.mem_filter.mp he).2).2
    have hrepS : d.Represents (L ++ S) := by
      intro x y hy
      obtain ⟨e, he, hxy⟩ := hrep_alive x y hy
      rcases List.mem_append.mp he with heL | heA
      · exact ⟨e, List.mem_append_left _ heL, hxy⟩
      · have heb := hord_alive.2 e heA
        have heM : d.Marked e := by
          refine ⟨by omega, heb.2, ?_⟩
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy
          · exact d.M.flip hy
        cases hR : (R.get e.1).mem e.2 with
        | false =>
          have hmemS : e ∈ S := List.mem_filter.mpr ⟨heA, decide_eq_true ⟨heM, hR⟩⟩
          exact ⟨e, List.mem_append_right _ hmemS, hxy⟩
        | true =>
          rcases hex e.1 e.2 heM.1 hR with h1 | h2
          · exact ⟨e, List.mem_append_left _ h1, hxy⟩
          · exact ⟨(e.2, e.1), List.mem_append_left _ h2,
              hxy.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
    let cap : ℕ → ℕ := fun v => md.get v - (R.get v).len
    have hincS_cap : ∀ v < n, incCount S v ≤ cap v := by
      intro v hv
      have h1 := len_add_incCount_le_card hfR hdR hmR hordS hS_holds hS_new hv
      have h2 := hmd v hv
      dsimp only [cap]; omega
    have hS_le_alive : S.length ≤ alive.length := hsubS.length_le
    have hS_le_bCap : S.length ≤ sumRange (fun v => min (cap v) (degc.get v)) n / 2 := by
      have h2S : 2 * S.length ≤ sumRange (fun v => min (cap v) (degc.get v)) n := by
        rw [← sum_incCount S n hordS.2, sumRange_eq_sum]
        apply sum_le_sum
        intro v hv
        have hvn := mem_range.mp hv
        rw [hdegc v hvn]
        exact le_min (hincS_cap v hvn) (incCount_filter_le alive _ v)
      omega
    have hS_le_bStar :
        S.length ≤
          sumRange (fun v => if Nat.blt (cap v) (degc.get v) then cap v else 0) n +
          (alive.filter fun e =>
            Nat.ble (degc.get e.1) (cap e.1) && Nat.ble (degc.get e.2) (cap e.2)).length := by
      have hsb := star_bound_aux hsubS hord_alive.2 cap hincS_cap
      have hsum_eq :
          sumRange (fun v => if Nat.blt (cap v) (degc.get v) then cap v else 0) n =
            ∑ v ∈ range n, if cap v < incCount alive v then cap v else 0 := by
        rw [sumRange_eq_sum]
        apply sum_congr rfl
        intro v hv
        rw [hdegc v (mem_range.mp hv)]
        by_cases hlt : cap v < incCount alive v
        · rw [ite_eq_left (Nat.blt_eq.mpr hlt), ite_eq_left hlt]
        · have hnot : ¬ Nat.blt (cap v) (incCount alive v) = true :=
            fun h => hlt (Nat.blt_eq.mp h)
          rw [ite_eq_right hnot, ite_eq_right hlt]
      have hflt_eq :
          alive.filter (fun e => Nat.ble (degc.get e.1) (cap e.1) && Nat.ble (degc.get e.2) (cap e.2)) =
            alive.filter (fun e => Nat.ble (incCount alive e.1) (cap e.1) &&
              Nat.ble (incCount alive e.2) (cap e.2)) := by
        apply List.filter_congr
        intro e he
        have heb := hord_alive.2 e he
        rw [hdegc e.1 (by omega), hdegc e.2 heb.2]
      rw [hsum_eq, hflt_eq]
      exact hsb
    let bCap := sumRange (fun v => min (cap v) (degc.get v)) n / 2
    let bStar :=
      sumRange (fun v => if Nat.blt (cap v) (degc.get v) then cap v else 0) n +
      (alive.filter (fun e =>
        Nat.ble (degc.get e.1) (cap e.1) && Nat.ble (degc.get e.2) (cap e.2))).length
    let madd := min alive.length (min bCap bStar)
    have hS_le_madd : S.length ≤ madd := le_min hS_le_alive (le_min hS_le_bCap hS_le_bStar)
    obtain ⟨hbad_len, hbad_w⟩ := covers_bad hrepS
    rw [List.length_append] at hbad_len
    have hmadd_not : ¬ Nat.blt (L.length + madd) 10 = true := by
      intro h; rw [Nat.blt_eq] at h; omega
    rw [ite_eq_right hmadd_not]
    have hbad_score : 3850 < (L.map (fPrice A)).sum + 420 * S.length := by
      have htot : Tree.total d.M.w ((L ++ S).map fun p => (d.f p.1, d.f p.2)) =
          Tree.total d.M.w (L.map fun p => (d.f p.1, d.f p.2)) +
          Tree.total d.M.w (S.map fun p => (d.f p.1, d.f p.2)) := by
        simp [Tree.total, List.map_append, List.sum_append]
      have h1 := total_le_prices hfA hdA hL
      have h2 := total_le_420 hS_holds
      omega
    change (match alive with
      | [] => Nat.ble (L.map (fPrice A)).sum 3850
      | p :: rest =>
        if Nat.ble madd 2 && Nat.ble ((L.map (fPrice A)).sum + 420 * madd) 3850 then true else
        fScan r n preds fuel A R L rest &&
          (if Nat.blt (R.get p.1).len (md.get p.1) &&
              Nat.blt (R.get p.2).len (md.get p.2) &&
              fCanLink A R p.1 p.2 then
             let R' := R.link p.1 p.2
             fProp R' p L (fun B => fScan r n preds fuel B R' (p :: L) rest) (A.link p.1 p.2)
           else true)) = false
    cases hal_eq : alive with
    | nil =>
      have hS_nil : S = [] := by simp [S, hal_eq]
      have hlen0 : S.length = 0 := by rw [hS_nil]; rfl
      rw [Bool.eq_false_iff]
      intro h; rw [Nat.ble_eq] at h; omega
    | cons p rest =>
      dsimp only
      have hscore_not :
          ¬ (Nat.ble madd 2 && Nat.ble ((L.map (fPrice A)).sum + 420 * madd) 3850) = true := by
        intro h
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
        have hmul : 420 * S.length ≤ 420 * madd := Nat.mul_le_mul_left 420 hS_le_madd
        omega
      rw [ite_eq_right hscore_not]
      have hrest_lt : rest.length < fuel := by
        have h1 : alive.length ≤ C.length := hsub_alive.length_le
        rw [hal_eq, List.length_cons] at h1
        omega
      have hord_rest : OrderedCands n rest := by
        rw [hal_eq] at hord_alive
        exact ⟨(List.nodup_cons.mp hord_alive.1).2,
          fun q hq => hord_alive.2 q (List.mem_cons_of_mem _ hq)⟩
      by_cases hkeep : d.Represents (L ++ rest)
      · have hskip := fScan_ok hsym hrest_lt hfA hdA hmA hfR hdR hmR hL hcov hex hord_rest hkeep
        rw [hskip, Bool.false_and]
      · have hp_mem : p ∈ alive := by rw [hal_eq]; exact List.mem_cons_self
        have hpb := hord_alive.2 p hp_mem
        have hneed : d.Marked p ∧ (R.get p.1).mem p.2 = false := by
          by_contra hno
          apply hkeep
          intro x y hy
          obtain ⟨q, hq, he⟩ := hrep_alive x y hy
          rcases List.mem_append.mp hq with hqL | hqA
          · exact ⟨q, List.mem_append_left _ hqL, he⟩
          · rw [hal_eq] at hqA
            rcases List.mem_cons.mp hqA with rfl | hqR
            · have hqM : d.Marked q := by
                refine ⟨by omega, hpb.2, ?_⟩
                rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hy
                · exact d.M.flip hy
              have hRq : (R.get q.1).mem q.2 = true := by
                cases hrq : (R.get q.1).mem q.2 with
                | true => rfl
                | false => exact (hno ⟨hqM, hrq⟩).elim
              rcases hex q.1 q.2 hqM.1 hRq with h1 | h2
              · exact ⟨q, List.mem_append_left _ h1, he⟩
              · exact ⟨(q.2, q.1), List.mem_append_left _ h2,
                  he.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
            · exact ⟨q, List.mem_append_right _ hqR, he⟩
        have hnot2 : (R.get p.2).mem p.1 = false := by
          cases h2 : (R.get p.2).mem p.1 with
          | false => rfl
          | true =>
            have := hmR p.2 p.1 hneed.1.2.1 hneed.1.1 h2
            simp [hneed.2] at this
        have hdeg1 : (R.get p.1).len < md.get p.1 :=
          (hfR.room hdR hneed.1 hneed.2).trans_le (hmd p.1 hneed.1.1)
        have hdeg2 : (R.get p.2).len < md.get p.2 :=
          (hfR.room hdR ⟨hneed.1.2.1, hneed.1.1, d.M.flip hneed.1.2.2⟩ hnot2).trans_le
            (hmd p.2 hneed.1.2.1)
        have hcan : fCanLink A R p.1 p.2 = true :=
          hfA.allow hdA hmA hfR (marked_present hneed.1)
        have hcond :
            (Nat.blt (R.get p.1).len (md.get p.1) &&
              Nat.blt (R.get p.2).len (md.get p.2) &&
              fCanLink A R p.1 p.2) = true := by
          simp [Nat.blt_eq, hdeg1, hdeg2, hcan]
        rw [ite_eq_left hcond]
        have hRcap : ∀ u, (d.M.R u).card ≤ 4 := fun u => (d.M.cap u).trans d.hr
        obtain ⟨hfR', hdR', hmR'⟩ := hfR.linked_all hdR hmR d.M.flip hRcap hneed.1
        obtain ⟨hfA', hdA', hmA'⟩ := hfA.linked_all hdA hmA d.M.rev d.M.four (marked_present hneed.1)
        have hL' : d.Holds (p :: L) := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hneed.1
          · exact hL q hq
        have hcov' : CoversR (R.link p.1 p.2) (p :: L) := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact mem_link_self hdR hfR d.M.flip hRcap hneed.1
          · obtain ⟨h1, h2⟩ := hcov q hq
            have hqm := hL q hq
            exact ⟨mem_link_of_mem hdR hfR d.M.flip hRcap hneed.1 hqm.1 h1,
              mem_link_of_mem hdR hfR d.M.flip hRcap hneed.1 hqm.2.1 h2⟩
        have hex' : ExactR n (R.link p.1 p.2) (p :: L) :=
          exactR_link hdR hfR d.M.flip hRcap hex hneed.1
        have hrep' : d.Represents ((p :: L) ++ rest) := by
          intro x y hy
          obtain ⟨q, hq, he⟩ := hrep_alive x y hy
          refine ⟨q, ?_, he⟩
          rw [hal_eq] at hq
          simp only [List.mem_append, List.mem_cons] at hq ⊢
          tauto
        have hk (B : Graph) (hfB : d.Fits B d.M.A) (hdB : B.Nodup n) (hmB : B.Mirror n) :
            fScan r n preds fuel B (R.link p.1 p.2) (p :: L) rest = false :=
          fScan_ok hsym hrest_lt hfB hdB hmB hfR' hdR' hmR' hL' hcov' hex' hord_rest hrep'
        rw [fProp_ok hfR' hneed.1 hL hk hfA' hdA' hmA', Bool.and_false]

end DenseView
end ErdosNesetrilDelta4.Appendix.Fast
