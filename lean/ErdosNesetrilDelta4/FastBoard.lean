module

public import ErdosNesetrilDelta4.FastScan
public import ErdosNesetrilDelta4.Canonical

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Fast

open Finset ErdosNesetrilDelta4.Appendix.Tree

def fN (b : Board) : ℕ := 5 + b.slots.length

def adjPreds : ℕ → List Column → List (ℕ × ℕ)
  | _, [] => []
  | _, [_] => []
  | idx, c1 :: c2 :: cs =>
    if decide (c1.1 = c2.1 ∧ c1.2 < c2.2) then
      (idx, idx + 1) :: adjPreds (idx + 1) (c2 :: cs)
    else
      adjPreds (idx + 1) (c2 :: cs)

def fPreds (b : Board) : List (ℕ × ℕ) := adjPreds 5 b.slots

def fSpokes (b : Board) : List Edge :=
  (rows.filter fun i => decide (b.spoke i)).map fun i => (0, 1 + i.val)

def fNearAux : ℕ → List Column → List Edge
  | _, [] => []
  | idx, c :: cs =>
    ((rows.filter fun i => decide (i ∈ c.1)).map fun i => (1 + i.val, idx)) ++
      fNearAux (idx + 1) cs

def fNear (b : Board) : List Edge := fNearAux 5 b.slots

def fBase (b : Board) : List Edge :=
  ((rows.map fun i => (0, 1 + i.val)) ++
    (if b.chord then [(3, 4)] else [])) ++ fNear b

def fFarPair (b : Board) (c d : Column) : Bool :=
  rows.all (fun i => !decide (b.spoke i) || decide (i ∈ c.1) || decide (i ∈ d.1)) &&
    rows.all (fun i => !decide (i ∈ c.1) || !decide (i ∈ d.1))

def fFarRest (b : Board) (a : ℕ) (c : Column) : ℕ → List Column → List Edge
  | _, [] => []
  | j, d :: ds =>
    (if fFarPair b c d then [(a, j)] else []) ++ fFarRest b a c (j + 1) ds

def fFarAux (b : Board) : ℕ → List Column → List Edge
  | _, [] => []
  | i, c :: cs => fFarRest b i c (i + 1) cs ++ fFarAux b (i + 1) cs

def fFar (b : Board) : List Edge := fFarAux b 5 b.slots

def fCheck (b : Board) : Bool :=
  if rows.any (fun i => decide (3 < b.chordAt i + b.uses i)) then true else
    let opts := fNear b ++ fFar b
    fScan b.r (fN b) (fPreds b) (opts.length + 1)
      (Graph.build (fBase b)) (Graph.build (fSpokes b)) (fSpokes b) opts

lemma mem_adjPreds : ∀ (start : ℕ) (cs : List Column) {q : ℕ × ℕ},
    q ∈ adjPreds start cs →
      ∃ (k : ℕ) (h1 : k + 1 < cs.length),
        q = (start + k, start + k + 1) ∧
        (cs[k]'(by omega)).1 = (cs[k + 1]'h1).1 ∧
        (cs[k]'(by omega)).2 < (cs[k + 1]'h1).2
  | _, [], _, h => (List.not_mem_nil h).elim
  | _, [_], _, h => (List.not_mem_nil h).elim
  | start, c1 :: c2 :: cs, q, h => by
    unfold adjPreds at h
    split at h
    · rename_i hc
      rcases List.mem_cons.mp h with rfl | htail
      · have h' := of_decide_eq_true hc
        exact ⟨0, by simp, rfl, h'.1, h'.2⟩
      · obtain ⟨k, hk, rfl, h1, h2⟩ := mem_adjPreds (start + 1) (c2 :: cs) htail
        refine ⟨k + 1, by simp at hk ⊢; omega, ?_, h1, h2⟩
        ext <;> simp <;> omega
    · obtain ⟨k, hk, rfl, h1, h2⟩ := mem_adjPreds (start + 1) (c2 :: cs) h
      refine ⟨k + 1, by simp at hk ⊢; omega, ?_, h1, h2⟩
      ext <;> simp <;> omega

lemma mem_fNearAux : ∀ (start : ℕ) (cs : List Column) (e : Edge),
    e ∈ fNearAux start cs ↔
      ∃ (k : ℕ) (hk : k < cs.length) (i : Row),
        i ∈ (cs[k]'hk).1 ∧ e = (1 + i.val, start + k)
  | _, [], _ => by simp [fNearAux]
  | start, c :: cs, e => by
    rw [fNearAux, List.mem_append, mem_fNearAux (start + 1) cs e]
    simp only [List.mem_map, List.mem_filter, in_rows, true_and, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨k, hk, i, hi, rfl⟩)
      · exact ⟨0, by simp, i, hi, by simp⟩
      · exact ⟨k + 1, by simp; omega, i, hi, Prod.ext rfl (by omega)⟩
    · rintro ⟨k, hk, i, hi, rfl⟩
      cases k with
      | zero => exact Or.inl ⟨i, hi, by simp⟩
      | succ k =>
        exact Or.inr ⟨k, by simp at hk; omega, i, hi, Prod.ext rfl (by omega)⟩

lemma nodup_fNearAux : ∀ (start : ℕ) (cs : List Column), (fNearAux start cs).Nodup
  | _, [] => List.nodup_nil
  | start, c :: cs => by
    rw [fNearAux, List.nodup_append]
    refine ⟨?_, nodup_fNearAux (start + 1) cs, ?_⟩
    · apply List.Nodup.map
      · intro i j hij
        have hv : i.val = j.val := by
          have := congrArg Prod.fst hij
          dsimp at this; omega
        exact Fin.ext hv
      · exact (by decide : rows.Nodup).filter _
    · intro e1 he1 e2 he2 heq
      subst heq
      simp only [List.mem_map, List.mem_filter] at he1
      obtain ⟨i, _, rfl⟩ := he1
      obtain ⟨k, _, _, _, h2⟩ := (mem_fNearAux (start + 1) cs _).mp he2
      have := congrArg Prod.snd h2
      dsimp at this; omega

lemma mem_fFarRest (b : Board) (a : ℕ) (c : Column) :
    ∀ (start : ℕ) (ds : List Column) (e : Edge),
      e ∈ fFarRest b a c start ds ↔
        ∃ (k : ℕ) (hk : k < ds.length), fFarPair b c (ds[k]'hk) = true ∧ e = (a, start + k)
  | _, [], _ => by simp [fFarRest]
  | start, d :: ds, e => by
    rw [fFarRest, List.mem_append, mem_fFarRest b a c (start + 1) ds e]
    constructor
    · rintro (h | ⟨k, hk, hp, rfl⟩)
      · split at h
        · rename_i hp
          obtain rfl := List.mem_singleton.mp h
          exact ⟨0, by simp, hp, by simp⟩
        · exact (List.not_mem_nil h).elim
      · exact ⟨k + 1, by simp; omega, hp, Prod.ext rfl (by omega)⟩
    · rintro ⟨k, hk, hp, rfl⟩
      cases k with
      | zero =>
        left
        simp only [List.getElem_cons_zero] at hp
        rw [ite_eq_left hp]
        exact List.mem_singleton.mpr (by simp)
      | succ k =>
        right
        exact ⟨k, by simp at hk; omega, hp, Prod.ext rfl (by omega)⟩

lemma nodup_fFarRest (b : Board) (a : ℕ) (c : Column) :
    ∀ (start : ℕ) (ds : List Column), (fFarRest b a c start ds).Nodup
  | _, [] => List.nodup_nil
  | start, d :: ds => by
    rw [fFarRest, List.nodup_append]
    refine ⟨?_, nodup_fFarRest b a c (start + 1) ds, ?_⟩
    · split
      · exact List.nodup_singleton _
      · exact List.nodup_nil
    · intro e1 he1 e2 he2 heq
      subst heq
      split at he1
      · obtain rfl := List.mem_singleton.mp he1
        obtain ⟨k, _, _, h2⟩ := (mem_fFarRest b a c (start + 1) ds _).mp he2
        have := congrArg Prod.snd h2
        dsimp at this; omega
      · exact (List.not_mem_nil he1).elim

lemma mem_fFarAux (b : Board) : ∀ (start : ℕ) (cs : List Column) (e : Edge),
    e ∈ fFarAux b start cs ↔
      ∃ (k1 k2 : ℕ) (h1 : k1 < cs.length) (h2 : k2 < cs.length),
        k1 < k2 ∧ fFarPair b (cs[k1]'h1) (cs[k2]'h2) = true ∧
        e = (start + k1, start + k2)
  | _, [], _ => by simp [fFarAux]
  | start, c :: cs, e => by
    rw [fFarAux, List.mem_append, mem_fFarRest, mem_fFarAux b (start + 1) cs e]
    constructor
    · rintro (⟨k, hk, hp, rfl⟩ | ⟨k1, k2, h1, h2, hlt, hp, rfl⟩)
      · exact ⟨0, k + 1, by simp, by simp; omega, by omega, hp,
          Prod.ext (by omega) (by omega)⟩
      · exact ⟨k1 + 1, k2 + 1, by simp; omega, by simp; omega, by omega, hp,
          Prod.ext (by omega) (by omega)⟩
    · rintro ⟨k1, k2, h1, h2, hlt, hp, rfl⟩
      cases k1 with
      | zero =>
        cases k2 with
        | zero => omega
        | succ k2 =>
          left
          exact ⟨k2, by simp at h2; omega, hp, Prod.ext (by omega) (by omega)⟩
      | succ k1 =>
        cases k2 with
        | zero => omega
        | succ k2 =>
          right
          exact ⟨k1, k2, by simp at h1; omega, by simp at h2; omega, by omega, hp,
            Prod.ext (by omega) (by omega)⟩

lemma nodup_fFarAux (b : Board) : ∀ (start : ℕ) (cs : List Column), (fFarAux b start cs).Nodup
  | _, [] => List.nodup_nil
  | start, c :: cs => by
    rw [fFarAux, List.nodup_append]
    refine ⟨nodup_fFarRest b start c (start + 1) cs, nodup_fFarAux b (start + 1) cs, ?_⟩
    intro e1 he1 e2 he2 heq
    subst heq
    obtain ⟨_, _, _, rfl⟩ := (mem_fFarRest b start c (start + 1) cs e1).mp he1
    obtain ⟨k1, _, _, _, _, _, h2⟩ := (mem_fFarAux b (start + 1) cs _).mp he2
    have := congrArg Prod.fst h2
    dsimp at this; omega

lemma ordered_opts (b : Board) :
    (fNear b ++ fFar b).Nodup ∧ ∀ e ∈ fNear b ++ fFar b, e.1 < e.2 ∧ e.2 < fN b := by
  constructor
  · rw [List.nodup_append]
    refine ⟨nodup_fNearAux 5 b.slots, nodup_fFarAux b 5 b.slots, fun e1 he1 e2 he2 heq => ?_⟩
    subst heq
    obtain ⟨_, _, i, _, rfl⟩ := (mem_fNearAux 5 b.slots e1).mp he1
    obtain ⟨k1, _, _, _, _, _, h2⟩ := (mem_fFarAux b 5 b.slots _).mp he2
    have hf := congrArg Prod.fst h2
    dsimp at hf
    have := i.isLt
    omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨k, hk, i, _, rfl⟩ := (mem_fNearAux 5 b.slots e).mp he
      have := i.isLt
      dsimp [fN]; omega
    · obtain ⟨k1, k2, _, h2, hlt, _, rfl⟩ := (mem_fFarAux b 5 b.slots e).mp he
      dsimp [fN]; omega

lemma fFarPair_iff (b : Board) (c d : Column) :
    fFarPair b c d = true ↔
      (∀ i : Row, b.spoke i → i ∈ c.1 ∨ i ∈ d.1) ∧ (∀ i ∈ c.1, i ∉ d.1) := by
  unfold fFarPair
  simp only [Bool.and_eq_true, List.all_eq_true, in_rows, forall_const,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hic hid => ?_⟩
    · rcases h1 i with (hno | hc) | hd
      · exact (hno hi).elim
      · exact Or.inl hc
      · exact Or.inr hd
    · rcases h2 i with hnc | hnd
      · exact hnc hic
      · exact hnd hid
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : b.spoke i
      · rcases h1 i hi with hc | hd
        · exact Or.inl (Or.inr hc)
        · exact Or.inr hd
      · exact Or.inl (Or.inl hi)
    · by_cases hc : i ∈ c.1
      · exact Or.inr (h2 i hc)
      · exact Or.inl hc

lemma slots_nodup (b : Board) : b.slots.Nodup := by
  unfold Board.slots
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, by decide, ?_⟩
  · apply List.Nodup.map
    · intro S T h; exact congrArg Prod.fst h
    · exact (by decide : pairs.Nodup).filter _
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · apply List.Nodup.map
      · intro a b h; exact congrArg Prod.snd h
      · exact List.nodup_range
    · have hnd : rows.Pairwise (· ≠ ·) := by decide
      rw [List.pairwise_iff_getElem] at hnd
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hlt
      have hne : rows[a]'ha ≠ rows[b]'hb := hnd a b ha hb hlt
      intro c hc1 hc2
      simp only [List.mem_map, List.mem_range] at hc1 hc2
      obtain ⟨_, _, rfl⟩ := hc1
      obtain ⟨_, _, heq⟩ := hc2
      have hs : ({rows[b]'hb} : Kind) = {rows[a]'ha} := congrArg Prod.fst heq
      exact hne (singleton_injective hs).symm
  · intro c hc1 d hc2 heq
    subst heq
    simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range] at hc1 hc2
    obtain ⟨S, ⟨hSp, _⟩, rfl⟩ := hc1
    obtain ⟨i, _, _, _, heq⟩ := hc2
    have hcard : S.card = 2 := (in_pairs S).mp hSp
    have hs : ({i} : Kind) = S := congrArg Prod.fst heq
    rw [← hs, card_singleton] at hcard
    omega
  · intro c hc1 d hc2 heq
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
    rcases List.mem_append.mp hc1 with hc1 | hc1
    · simp only [List.mem_map, List.mem_filter] at hc1
      obtain ⟨S, ⟨hSp, _⟩, rfl⟩ := hc1
      have hcard : S.card = 2 := (in_pairs S).mp hSp
      rcases hc2 with h | h <;>
        (have hs : S = ∅ := congrArg Prod.fst h; rw [hs, card_empty] at hcard; omega)
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hc1
      obtain ⟨i, _, _, _, rfl⟩ := hc1
      rcases hc2 with h | h <;>
        (have hs : ({i} : Kind) = ∅ := congrArg Prod.fst h; exact singleton_ne_empty i hs)

lemma sum_uses_eq_two_mul {D : Finset Kind} (hD : D ⊆ pairs.toFinset) :
    ∑ i : Row, (D.filter (i ∈ ·)).card = 2 * D.card := by
  have h1 : ∀ i : Row, (D.filter (i ∈ ·)).card = ∑ S ∈ D, if i ∈ S then 1 else 0 := fun i => by
    rw [card_filter]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ S ∈ D, (∑ i : Row, if i ∈ S then 1 else 0) = 2 := by
    intro S hS
    have hcard : S.card = 2 := (in_pairs S).mp (List.mem_toFinset.mp (hD hS))
    rw [← card_filter]
    have heq : (univ.filter fun i : Row => i ∈ S) = S := by ext i; simp
    rw [heq, hcard]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

lemma fN_le_20 {b : Board} (hD : b.doubles ⊆ pairs.toFinset)
    (hok : ∀ i : Row, b.chordAt i + b.uses i ≤ 3) : fN b ≤ 20 := by
  have hlen_dbl : (pairs.filter fun S => decide (S ∈ b.doubles)).length = b.doubles.card := by
    have hnd : (pairs.filter fun S => decide (S ∈ b.doubles)).Nodup :=
      (by decide : pairs.Nodup).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext S
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hD h), h⟩⟩
  have hlen_sng :
      (rows.flatMap fun i => (List.range (b.left i)).map fun k => (({i} : Kind), k)).length =
        ∑ i : Row, b.left i := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_range]
    have hrows : rows = [0, 1, 2, 3] := rfl
    have hsum4 : ∀ g : Row → ℕ, (∑ i : Row, g i) = g 0 + (g 1 + (g 2 + g 3)) := by
      intro g
      rw [show (Finset.univ : Finset Row) = insert (0 : Row) (insert 1 (insert 2 {3})) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hrows, hsum4]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hsum_left : (∑ i : Row, b.left i) + ∑ i : Row, b.uses i ≤ 12 := by
    rw [← sum_add_distrib]
    have hle : ∀ i : Row, b.left i + b.uses i ≤ 3 := fun i => by
      have := hok i
      unfold Board.left
      omega
    calc ∑ i : Row, (b.left i + b.uses i)
        ≤ ∑ _i : Row, 3 := sum_le_sum fun i _ => hle i
      _ = 12 := by decide
  have huses : ∑ i : Row, b.uses i = 2 * b.doubles.card := sum_uses_eq_two_mul hD
  unfold fN Board.slots
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  rw [hlen_dbl, hlen_sng]
  omega

section PackingDense

open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {r : ℕ} {p : Root V r} (u : Root.Packing p)

noncomputable def sortedBlock (S : Kind) : List V :=
  (u.block S).toList.mergeSort (fun x y => decide ((p.M.R y).card ≤ (p.M.R x).card))

lemma sortedBlock_perm (S : Kind) : (sortedBlock u S).Perm (u.block S).toList :=
  List.mergeSort_perm _ _

lemma sortedBlock_length (S : Kind) : (sortedBlock u S).length = (u.block S).card := by
  rw [(sortedBlock_perm u S).length_eq, length_toList]

lemma sortedBlock_nodup (S : Kind) : (sortedBlock u S).Nodup :=
  (sortedBlock_perm u S).nodup_iff.mpr (nodup_toList _)

lemma mem_sortedBlock (S : Kind) (x : V) : x ∈ sortedBlock u S ↔ x ∈ u.block S := by
  rw [(sortedBlock_perm u S).mem_iff, mem_toList]

lemma sortedBlock_pairwise (S : Kind) :
    (sortedBlock u S).Pairwise (fun x y => (p.M.R y).card ≤ (p.M.R x).card) := by
  have hp := List.pairwise_mergeSort (l := (u.block S).toList)
    (le := fun x y => decide ((p.M.R y).card ≤ (p.M.R x).card))
    (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
    (fun a b => by
      by_cases h : (p.M.R b).card ≤ (p.M.R a).card
      · simp [h]
      · have h' : (p.M.R a).card ≤ (p.M.R b).card := by omega
        simp [h'])
  exact hp.imp fun h => of_decide_eq_true h

noncomputable def readSorted (c : Column) : V :=
  (sortedBlock u c.1).getD c.2 p.v

lemma readSorted_eq_getElem {c : Column} (hc : c ∈ p.data.slots) :
    readSorted u c = (sortedBlock u c.1)[c.2]'(by
      rw [sortedBlock_length]; exact (u.number c.1 c.2).mp hc) := by
  unfold readSorted
  have hlt : c.2 < (sortedBlock u c.1).length := by
    rw [sortedBlock_length]; exact (u.number c.1 c.2).mp hc
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

lemma readSorted_at {c : Column} (hc : c ∈ p.data.slots) :
    p.Outer (readSorted u c) ∧ p.mask (readSorted u c) = c.1 := by
  rw [readSorted_eq_getElem u hc]
  have hmem : (sortedBlock u c.1)[c.2]'(by rw [sortedBlock_length]; exact (u.number c.1 c.2).mp hc) ∈
      sortedBlock u c.1 := List.getElem_mem _
  exact p.group_mem.mp (u.within _ ((mem_sortedBlock u c.1 _).mp hmem))

lemma readSorted_inj {c d : Column} (hc : c ∈ p.data.slots) (hd : d ∈ p.data.slots)
    (he : readSorted u c = readSorted u d) : c = d := by
  have hs : c.1 = d.1 :=
    (readSorted_at u hc).2.symm.trans ((congrArg p.mask he).trans (readSorted_at u hd).2)
  obtain ⟨S, k⟩ := c
  obtain ⟨T, l⟩ := d
  change S = T at hs
  subst T
  rw [readSorted_eq_getElem u hc, readSorted_eq_getElem u hd] at he
  have hnd := sortedBlock_nodup u S
  have hkl : k = l := (List.Nodup.getElem_inj_iff hnd).mp he
  exact Prod.ext rfl hkl

lemma find_sorted {x : V} (hx : p.Outer x) (he : p.mask x = ∅ → x ∈ p.loose) :
    ∃ (k : ℕ) (hk : k < p.data.slots.length),
      readSorted u (p.data.slots[k]'hk) = x := by
  have hm : x ∈ u.block (p.mask x) := by
    unfold Root.Packing.block
    split
    · exact u.covers (he (by assumption))
    · exact p.group_mem.mpr ⟨hx, rfl⟩
  obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem ((mem_sortedBlock u (p.mask x) x).mpr hm)
  have hjc : j < (u.block (p.mask x)).card := by rwa [sortedBlock_length] at hj
  have hslot : (p.mask x, j) ∈ p.data.slots := (u.number (p.mask x) j).mpr hjc
  obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hslot
  refine ⟨k, hk, ?_⟩
  rw [hck, readSorted_eq_getElem u hslot]
  exact hxj

noncomputable def denseF : ℕ → V
  | 0 => p.v
  | 1 => p.t 0
  | 2 => p.t 1
  | 3 => p.t 2
  | 4 => p.t 3
  | k + 5 => readSorted u (p.data.slots.getD k (∅, 0))

lemma denseF_row (i : Row) : denseF u (1 + i.val) = p.t i := by
  fin_cases i <;> rfl

lemma denseF_col {k : ℕ} (hk : k < p.data.slots.length) :
    denseF u (5 + k) = readSorted u (p.data.slots[k]'hk) := by
  have hadd : 5 + k = k + 5 := Nat.add_comm 5 k
  rw [hadd, denseF]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

lemma denseF_inj {a b : ℕ} (ha : a < fN p.data) (hb : b < fN p.data)
    (he : denseF u a = denseF u b) : a = b := by
  have hcase : ∀ m, m < fN p.data →
      (m = 0 ∧ denseF u m = p.v) ∨
      (∃ i : Row, m = 1 + i.val ∧ denseF u m = p.t i) ∨
      (∃ (k : ℕ) (hk : k < p.data.slots.length),
        m = 5 + k ∧ denseF u m = readSorted u (p.data.slots[k]'hk)) := by
    intro m hm
    by_cases h0 : m = 0
    · exact Or.inl ⟨h0, by rw [h0, denseF]⟩
    · by_cases h5 : m < 5
      · rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨0, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨1, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨2, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨3, rfl, rfl⟩)
      · refine Or.inr (Or.inr ⟨m - 5, by unfold fN at hm; omega, by omega, ?_⟩)
        have h1 : m = 5 + (m - 5) := by omega
        conv => lhs; rw [h1]
        exact denseF_col u _
  rcases hcase a ha with ⟨rfl, ha0⟩ | ⟨i, rfl, hai⟩ | ⟨k, hk, rfl, hak⟩ <;>
    rcases hcase b hb with ⟨rfl, hb0⟩ | ⟨j, rfl, hbj⟩ | ⟨l, hl, rfl, hbl⟩
  · rfl
  · rw [ha0, hbj] at he; exact (p.different j he.symm).elim
  · rw [ha0, hbl] at he
    exact ((readSorted_at u (List.getElem_mem hl)).1.1 he.symm).elim
  · rw [hai, hb0] at he; exact (p.different i he).elim
  · rw [hai, hbj] at he
    have hij := p.mono he
    rw [hij]
  · rw [hai, hbl] at he
    exact ((readSorted_at u (List.getElem_mem hl)).1.2 (he ▸ p.at_root i)).elim
  · rw [hak, hb0] at he
    exact ((readSorted_at u (List.getElem_mem hk)).1.1 he).elim
  · rw [hak, hbj] at he
    exact ((readSorted_at u (List.getElem_mem hk)).1.2 (he.symm ▸ p.at_root j)).elim
  · rw [hak, hbl] at he
    have hcd := readSorted_inj u (List.getElem_mem hk) (List.getElem_mem hl) he
    have hkl := (List.Nodup.getElem_inj_iff (slots_nodup p.data)).mp hcd
    rw [hkl]

noncomputable def denseView : DenseView V r (fN p.data) where
  hn := fN_le_20 (filter_subset _ _) (fun i => by have := p.row_sum i; omega)
  hr := p.high
  M := p.M
  f := denseF u
  inj := fun ha hb he => denseF_inj u ha hb he

lemma denseView_sym : (denseView u).Sym (fPreds p.data) := by
  have hstep : ∀ {c1 c2 : Column}, c1 ∈ p.data.slots → c2 ∈ p.data.slots →
      c1.1 = c2.1 → c1.2 < c2.2 →
      (p.M.R (readSorted u c2)).card ≤ (p.M.R (readSorted u c1)).card := by
    rintro ⟨S, i1⟩ ⟨T, i2⟩ hm1 hm2 hS hlt
    change S = T at hS
    subst T
    rw [readSorted_eq_getElem u hm1, readSorted_eq_getElem u hm2]
    exact List.pairwise_iff_getElem.mp (sortedBlock_pairwise u S) i1 i2 _ _ hlt
  intro q hq
  obtain ⟨k, hk, rfl, hS, hlt⟩ := mem_adjPreds 5 p.data.slots hq
  have hk1 : k < p.data.slots.length := by omega
  refine ⟨by unfold fN; omega, by unfold fN; omega, ?_⟩
  change (p.M.R (denseF u (5 + (k + 1)))).card ≤ (p.M.R (denseF u (5 + k))).card
  rw [denseF_col u hk, denseF_col u hk1]
  exact hstep (List.getElem_mem hk1) (List.getElem_mem hk) hS hlt

lemma denseView_spokes : (denseView u).Holds (fSpokes p.data) := by
  intro e he
  simp only [fSpokes, List.mem_map, List.mem_filter, in_rows, true_and, decide_eq_true_eq] at he
  obtain ⟨i, hi, rfl⟩ := he
  refine ⟨by unfold fN; omega, by have := i.isLt; unfold fN; omega, ?_⟩
  change denseF u (1 + i.val) ∈ p.M.R (denseF u 0)
  rw [denseF_row, denseF]
  exact (p.marked i).mpr hi

lemma denseView_near (e : Edge) (he : e ∈ fNear p.data) : (denseView u).Present e := by
  obtain ⟨k, hk, i, hi, rfl⟩ := (mem_fNearAux 5 p.data.slots e).mp he
  refine ⟨by have := i.isLt; unfold fN; omega, by unfold fN; omega, ?_⟩
  change denseF u (5 + k) ∈ p.M.A (denseF u (1 + i.val))
  rw [denseF_col u hk, denseF_row, ← p.has, (readSorted_at u (List.getElem_mem hk)).2]
  exact hi

lemma denseView_base : ∀ e ∈ fBase p.data, (denseView u).Present e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      refine ⟨by unfold fN; omega, by have := i.isLt; unfold fN; omega, ?_⟩
      change denseF u (1 + i.val) ∈ p.M.A (denseF u 0)
      rw [denseF_row, denseF]
      exact p.at_root i
    · split at h
      · rename_i hc
        obtain rfl := List.mem_singleton.mp h
        refine ⟨by unfold fN; omega, by unfold fN; omega, ?_⟩
        change denseF u 4 ∈ p.M.A (denseF u 3)
        exact of_decide_eq_true hc
      · exact (List.not_mem_nil h).elim
  · exact denseView_near u e h

lemma denseView_cover : (denseView u).Represents (fSpokes p.data ++ (fNear p.data ++ fFar p.data)) := by
  let L := fSpokes p.data ++ (fNear p.data ++ fFar p.data)
  have root_case : ∀ {y : V}, y ∈ p.M.R p.v →
      ∃ e ∈ L, (denseF u e.1 = p.v ∧ denseF u e.2 = y) ∨
        (denseF u e.1 = y ∧ denseF u e.2 = p.v) := by
    intro y hy
    obtain ⟨i, rfl⟩ := (p.onto y).mp (p.M.sub hy)
    refine ⟨(0, 1 + i.val), List.mem_append_left _ ?_, Or.inl ⟨rfl, denseF_row u i⟩⟩
    simp only [fSpokes, List.mem_map, List.mem_filter, in_rows, true_and, decide_eq_true_eq]
    exact ⟨i, (p.marked i).mp hy, rfl⟩
  have row_case : ∀ {i : Row} {y : V}, y ∈ p.M.R (p.t i) → y ≠ p.v →
      ∃ e ∈ L, (denseF u e.1 = p.t i ∧ denseF u e.2 = y) ∨
        (denseF u e.1 = y ∧ denseF u e.2 = p.t i) := by
    intro i y hy hne
    have hout : p.Outer y := ⟨hne, fun h =>
      p.M.clean hy (p.M.rev (p.at_root i)) (p.M.rev h)⟩
    have hi : i ∈ p.mask y := (p.has i y).mpr (p.M.sub hy)
    obtain ⟨k, hk, hky⟩ := find_sorted u hout (fun hem => (notMem_empty i (hem ▸ hi)).elim)
    have hci : i ∈ (p.data.slots[k]'hk).1 := by
      rw [← (readSorted_at u (List.getElem_mem hk)).2, hky]
      exact hi
    refine ⟨(1 + i.val, 5 + k), List.mem_append_right _ (List.mem_append_left _ ?_),
      Or.inl ⟨denseF_row u i, (denseF_col u hk).trans hky⟩⟩
    exact (mem_fNearAux 5 p.data.slots _).mpr ⟨k, hk, i, hci, rfl⟩
  have far_case : ∀ {k1 k2 : ℕ} (h1 : k1 < p.data.slots.length) (h2 : k2 < p.data.slots.length),
      k1 < k2 → readSorted u (p.data.slots[k2]'h2) ∈ p.M.R (readSorted u (p.data.slots[k1]'h1)) →
      ∃ e ∈ L,
        (denseF u e.1 = readSorted u (p.data.slots[k1]'h1) ∧
         denseF u e.2 = readSorted u (p.data.slots[k2]'h2)) ∨
        (denseF u e.1 = readSorted u (p.data.slots[k2]'h2) ∧
         denseF u e.2 = readSorted u (p.data.slots[k1]'h1)) := by
    intro k1 k2 h1 h2 hlt hR
    obtain ⟨ho1, hm1⟩ := readSorted_at u (List.getElem_mem h1)
    obtain ⟨ho2, hm2⟩ := readSorted_at u (List.getElem_mem h2)
    have hfp : fFarPair p.data (p.data.slots[k1]'h1) (p.data.slots[k2]'h2) = true := by
      rw [fFarPair_iff]
      refine ⟨fun i hi => ?_, fun i hi1 hi2 => ?_⟩
      · rw [← hm1, ← hm2]
        exact p.split_far ho1 ho2 hR i hi
      · rw [← hm1, p.has] at hi1
        rw [← hm2, p.has] at hi2
        exact p.M.clean hR (p.M.rev hi1) (p.M.rev hi2)
    refine ⟨(5 + k1, 5 + k2), List.mem_append_right _ (List.mem_append_right _ ?_),
      Or.inl ⟨denseF_col u h1, denseF_col u h2⟩⟩
    exact (mem_fFarAux p.data 5 p.data.slots _).mpr ⟨k1, k2, h1, h2, hlt, hfp, rfl⟩
  intro x y hy
  by_cases hx : x = p.v
  · subst hx; exact root_case hy
  by_cases hy0 : y = p.v
  · subst hy0
    obtain ⟨e, he, h⟩ := root_case (p.M.flip hy)
    exact ⟨e, he, h.symm⟩
  by_cases ix : x ∈ p.M.A p.v
  · obtain ⟨i, rfl⟩ := (p.onto x).mp ix
    exact row_case hy hy0
  by_cases iy : y ∈ p.M.A p.v
  · obtain ⟨i, rfl⟩ := (p.onto y).mp iy
    obtain ⟨e, he, h⟩ := row_case (p.M.flip hy) hx
    exact ⟨e, he, h.symm⟩
  have hox : p.Outer x := ⟨hx, ix⟩
  have hoy : p.Outer y := ⟨hy0, iy⟩
  obtain ⟨k1, h1, hk1⟩ := find_sorted u hox fun hem => by
    simp only [Root.loose, mem_filter]
    exact ⟨p.group_mem.mpr ⟨hox, hem⟩, y, hy, hoy⟩
  obtain ⟨k2, h2, hk2⟩ := find_sorted u hoy fun hem => by
    simp only [Root.loose, mem_filter]
    exact ⟨p.group_mem.mpr ⟨hoy, hem⟩, x, p.M.flip hy, hox⟩
  subst x y
  rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
  · exact far_case h1 h2 hlt hy
  · exact (p.M.loop _ (p.M.sub hy)).elim
  · obtain ⟨e, he, h⟩ := far_case h2 h1 hgt (p.M.flip hy)
    exact ⟨e, he, h.symm⟩

include u in
theorem fast_fails : fCheck p.data = false := by
  have hn : ¬ rows.any (fun i => decide (3 < p.data.chordAt i + p.data.uses i)) = true := by
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨i, _, hi⟩ := h
    have := of_decide_eq_true hi
    have := p.row_sum i
    omega
  unfold fCheck
  rw [ite_eq_right hn]
  obtain ⟨hfA, hdA, hmA, _, _⟩ :=
    DenseView.build_ok (d := denseView u) p.M.rev p.M.four (denseView_base u)
  have hRcap : ∀ z, (p.M.R z).card ≤ 4 := fun z => (p.M.cap z).trans p.high
  obtain ⟨hfR, hdR, hmR, hcov, hex⟩ :=
    DenseView.build_ok (d := denseView u) p.M.flip hRcap (denseView_spokes u)
  exact DenseView.fScan_ok (denseView_sym u) (Nat.lt_succ_self _)
    hfA hdA hmA hfR hdR hmR (denseView_spokes u) hcov hex
    (ordered_opts p.data) (denseView_cover u)

end PackingDense

def fTest (r : ℕ) (chord : Bool) (n : Fin 64) : Bool :=
  let D := masks n.val
  if Reduced r D then fCheck (Board.mk r chord D) else true

end ErdosNesetrilDelta4.Appendix.Fast
