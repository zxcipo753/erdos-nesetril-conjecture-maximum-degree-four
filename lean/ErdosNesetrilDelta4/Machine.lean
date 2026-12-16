module

public import ErdosNesetrilDelta4.Cache

@[expose] public section

namespace ErdosNesetrilDelta4.Search

open Finset SimpleGraph

abbrev RunState (W : Type*) (t : ℕ) :=
  Sum (Groups W t) (Finset W × (W → Groups W t))

variable {W : Type*} [LinearOrder W] [Fintype W] {t : ℕ} {D : SimpleGraph W}
  [DecidableRel D.Adj] {U H P : Finset W} {x y : W} {B : Groups W t}
  {L : Finset (Label W t)} {T : W → Groups W t} {K r n : ℕ}

def start (x : W) (B : Groups W t) : RunState W t := .inr ({x},fun _ => B)

def absorb (B : Groups W t) (i : Fin t) (x : W) : Groups W t :=
  Function.update B i (insert x (B i))

def react (D : SimpleGraph W) [DecidableRel D.Adj] (U : Finset W) (T : W → Groups W t)
    (q : Ticket W t) : RunState W t :=
  let (x,i,y,j,z) := q
  let B := T x
  let R := rotated B i x y
  if BipartiteOn D (insert x (B i)) then .inl (absorb B i x)
  else if Improves D U B y R then start y R
  else start y (shifted R i j z)

def growTree (D : SimpleGraph W) [DecidableRel D.Adj] (H : Finset W) (T : W → Groups W t)
    (q : Ticket W t) : RunState W t :=
  let (x,i,y,_,_) := q
  let B := T x
  let P := flood D (B i) y
  .inr (H ∪ P,fun z => if z ∈ P then rotated B i x z else T z)

def tick (D : SimpleGraph W) [DecidableRel D.Adj] (U : Finset W)
    (s : RunState W t) : RunState W t :=
  match s with
  | .inl B => .inl B
  | .inr (H,T) =>
    match scan (tickets W t) (enabled D U H T) with
    | some q => react D U T q
    | none =>
      match scan (tickets W t) (fresh D H T) with
      | some q => growTree D H T q
      | none => s

def Done (D : SimpleGraph W) (U : Finset W) (B : Groups W t) : Prop :=
  (∀ i, BipartiteOn D (B i)) ∧ ∀ z ∈ U, ∃ i, z ∈ B i

def Budget (D : SimpleGraph W) (U : Finset W) (K n : ℕ) (s : RunState W t) : Prop :=
  match s with
  | .inl B => Done D U B
  | .inr (H,T) => ∃ L r, Census D U H L T ∧
      (∀ x ∈ H, rank K (potential D (T x)) = r) ∧
      r*(Fintype.card W+1) + (Fintype.card W-H.card) < n

omit [Fintype W] [DecidableRel D.Adj] in
lemma absorb_done (h : State D U x B) {i : Fin t} (hb : BipartiteOn D (insert x (B i))) :
    Done D U (absorb B i x) := by
  constructor
  · intro j
    by_cases e : j = i
    · subst j
      simpa only [absorb,Function.update_self] using hb
    simpa only [absorb,Function.update_of_ne e] using h.bi j
  · intro z hz
    rcases (h.cover z).mp hz with rfl|⟨j,hj⟩
    · exact ⟨i,by simp [absorb]⟩
    · refine ⟨j,?_⟩
      by_cases e : j = i
      · subst j
        simp [absorb,hj]
      simpa only [absorb,Function.update_of_ne e] using hj

omit [DecidableRel D.Adj] in
lemma start_budget (h : State D U x B)
    (hn : (rank K (potential D B) + 1) * (Fintype.card W + 1) ≤ n) :
    Budget D U K n (start x B) := by
  refine ⟨∅,rank K (potential D B),single_test h,fun _ _ => rfl,?_⟩
  rw [add_mul,one_mul] at hn
  omega

lemma restart {A : Groups W t} {d : ℕ} (hd : ∀ z, D.degree z ≤ d)
    (hK : K = (d/2+1)*U.card) (ha : Improves D U B y A)
    (hn : rank K (potential D B) * (Fintype.card W + 1) ≤ n) :
    Budget D U K n (start y A) := by
  obtain ⟨hs,hgain⟩ := ha
  have hb := hs.cost_bound hd
  have hle : (potential D A).2 ≤ K := by omega
  have hlt : rank K (potential D A) < rank K (potential D B) := by
    apply rank_decrease hle
    unfold NoGain Best at hgain
    unfold potential
    dsimp only
    omega
  exact start_budget hs ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)).trans hn)

lemma react_budget {d : ℕ} (hd : ∀ z, D.degree z ≤ d) (hK : K = (d/2+1)*U.card)
    (h : Census D U H L T)
    (he : ∀ x ∈ H, rank K (potential D (T x)) = r)
    (hn : r*(Fintype.card W+1) ≤ n) {q : Ticket W t} (hq : enabled D U H T q) :
    Budget D U K n (react D U T q) := by
  obtain ⟨x,i,y,j,z⟩ := q
  obtain ⟨hx,hq⟩ := hq
  rw [← he x hx] at hn
  unfold react
  dsimp only
  split
  · rename_i hb
    exact absorb_done (h.valid _ hx) hb
  · rename_i hb
    split
    · rename_i hr
      exact restart hd hK hr hn
    · rename_i hr
      exact restart hd hK ((hq.resolve_left hb).resolve_left hr) hn

lemma grow_budget (h : Census D U H L T) (hc : ∀ z ∈ H, Calm D U z (T z))
    (he : ∀ x ∈ H, rank K (potential D (T x)) = r)
    (hn : r*(Fintype.card W+1) + (Fintype.card W-H.card) < n+1)
    {q : Ticket W t} (hq : fresh D H T q) :
    Budget D U K n (growTree D H T q) := by
  obtain ⟨x,i,y,j,z⟩ := q
  let P := flood D (T x i) y
  have hq' : x ∈ H ∧ y ∈ T x i ∧ Tight D x (T x i) P ∧ Disjoint P H := hq
  obtain ⟨hx,_,hp,hd⟩ := hq'
  have stationary : ∀ z ∈ H, Piece D (T z i) P := by
    rcases h.classify x hx i P hp.part with hs|⟨C,hC,hfit⟩
    · exact hs.2
    obtain ⟨w,hw⟩ := hp.part.ne
    exact (disjoint_left.mp hd hw (h.support _ hC (hfit.sub hw))).elim
  have grown := h.expand (hc _ hx) hx hp hd stationary
  refine ⟨_,r,grown,?_,?_⟩
  · intro w hw
    by_cases hwp : w ∈ P
    · have eq := (((hc _ hx).rotation hp).2.2 w (mem_insert_of_mem hwp)).2.1
      change rank K (potential D (if w ∈ P then rotated (T x) i x w else T w)) = r
      rw [ite_eq_left hwp,eq,he _ hx]
    · change rank K (potential D (if w ∈ P then rotated (T x) i x w else T w)) = r
      rw [ite_eq_right hwp]
      exact he _ ((mem_union.mp hw).resolve_right hwp)
  · have hle := card_le_univ (H ∪ P)
    have hpos := card_pos.mpr hp.part.ne
    change r*(Fintype.card W+1) + (Fintype.card W-(H ∪ P).card) < n
    rw [card_union_of_disjoint hd.symm] at hle ⊢
    omega

theorem budget_step {d : ℕ} (hd : ∀ z, D.degree z ≤ d) (hK : K = (d/2+1)*U.card)
    (ht : ∀ z, D.degree z < 3*t)
    (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) →
      (∑ z ∈ Q, reciprocal t (D.degree z)) ≤ 8/5)
    (s : RunState W t) (hs : Budget D U K (n+1) s) : Budget D U K n (tick D U s) := by
  rcases s with B|⟨H,T⟩
  · exact hs
  obtain ⟨L,r,h,he,hn⟩ := hs
  unfold tick
  dsimp only
  cases hit₁ : scan (tickets W t) (enabled D U H T) with
  | some q => exact react_budget hd hK h he (by omega) (hit _ _ hit₁)
  | none =>
    have hc := quiet h hit₁
    cases hit₂ : scan (tickets W t) (fresh D H T) with
    | some q => exact grow_budget h hc he hn (hit _ _ hit₂)
    | none => exact (h.stuck_impossible hc (closed h hit₂) ht hcl).elim

def turns (n K : ℕ) := (K+1)^2 * (n+1)

def result (D : SimpleGraph W) [DecidableRel D.Adj] (U : Finset W)
    (x : W) (B : Groups W t) (K : ℕ) : Groups W t :=
  match (tick D U)^[turns (Fintype.card W) K] (start x B) with
  | .inl A => A
  | .inr _ => B

theorem result_done {d : ℕ} (hd : ∀ z, D.degree z ≤ d)
    (ht : ∀ z, D.degree z < 3*t)
    (hcl : ∀ Q : Finset W, D.IsClique (Q : Set W) →
      (∑ z ∈ Q, reciprocal t (D.degree z)) ≤ 8/5)
    (h : State D U x B) :
    Done D U (result D U x B ((d/2+1)*U.card)) := by
  let K := (d/2+1)*U.card
  have run (n : ℕ) (s : RunState W t) (hs : Budget D U K n s) :
      Budget D U K 0 ((tick D U)^[n] s) := by
    induction n generalizing s with
    | zero => exact hs
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih _ (budget_step hd rfl ht hcl s hs)
  have hb := h.cost_bound hd
  have hr : rank K (potential D B) < (K+1)^2 := rank_bound hb.2 (hb.1.trans hb.2)
  have hs := start_budget h (Nat.mul_le_mul_right (Fintype.card W+1) (Nat.succ_le_of_lt hr))
  have he := run (turns (Fintype.card W) K) _ hs
  change Done D U (result D U x B K)
  unfold result
  cases hrun : (tick D U)^[turns (Fintype.card W) K] (start x B) with
  | inl A =>
    rw [hrun] at he
    exact he
  | inr a =>
    rw [hrun] at he
    obtain ⟨_,_,_,_,hn⟩ := he
    omega

end ErdosNesetrilDelta4.Search
