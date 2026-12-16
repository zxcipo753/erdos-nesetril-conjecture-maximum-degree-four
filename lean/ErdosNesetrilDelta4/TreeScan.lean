module

public import ErdosNesetrilDelta4.TreeTable

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree

open Finset

def met (A : Table) (p q : Edge) : Bool :=
  decide (q.1 ∈ A p.1 ∨ q.2 ∈ A p.1 ∨ q.1 ∈ A p.2 ∨ q.2 ∈ A p.2)

def branch (A R : Table) (k : Table → Bool) (x y : ℕ) : Bool :=
  if canLink A R x y then k (link A x y) else true

/-- An unmet conflict has at most four possible joins. The continuation
receives the entire updated table, including the join just inserted. -/
def propagate (R : Table) (p : Edge) (L : List Edge) (k : Table → Bool) : Table → Bool :=
  L.foldr (fun q nextA A =>
    if met A p q then nextA A else
      branch A R nextA p.1 q.1 && branch A R nextA p.1 q.2 &&
      branch A R nextA p.2 q.1 && branch A R nextA p.2 q.2) k

def select (r n : ℕ) (p : Edge) (k : Table → List Edge → Bool)
    (A : Table) (L : List Edge) : Bool :=
  if L.length + n + 1 < 10 then true else
    k A L &&
      (if canMark r A (build L) p then
        propagate (build (p::L)) p L (fun B => k B (p::L)) (link A p.1 p.2)
      else true)

def scan (r : ℕ) (P : List Edge) : Table → List Edge → Bool :=
  List.rec (motive := fun _ => Table → List Edge → Bool)
    acceptable (fun p ps k => select r ps.length p k) P

namespace View

variable {V : Type*} [DecidableEq V] {r : ℕ} {d : View V r} {p q : Edge}
  {A R : Table} {L P : List Edge}

lemma branch_ok {k : Table → Bool} (h : d.Fits A d.M.A) (hr : d.Fits R d.M.R)
    (hm : Mirror A) (hk : ∀ B, d.Fits B d.M.A → Mirror B → k B = false)
    (x y : ℕ) (hp : d.Present (x,y)) : branch A R k x y = false := by
  rw [branch,ite_eq_left (h.allow hr hm hp)]
  exact hk _ (h.linked d.M.rev hp) (hm.join _ _)

lemma propagate_ok {k : Table → Bool} (hr : d.Fits R d.M.R)
    (hp : d.Marked p) (hl : d.Holds L)
    (hk : ∀ B, d.Fits B d.M.A → Mirror B → k B = false)
    (h : d.Fits A d.M.A) (hm : Mirror A) : propagate R p L k A = false := by
  induction L generalizing A with
  | nil => exact hk A h hm
  | cons q L ih =>
    have hq := hl q List.mem_cons_self
    let t := propagate R p L k
    have he (B : Table) (hb : d.Fits B d.M.A) (hb' : Mirror B) : t B = false :=
      ih (fun e hv => hl e (List.mem_cons_of_mem _ hv)) hb hb'
    change (if met A p q then t A else
      branch A R t p.1 q.1 && branch A R t p.1 q.2 &&
      branch A R t p.2 q.1 && branch A R t p.2 q.2) = false
    split
    · exact he A h hm
    rcases d.M.meet hp.2.2 hq.2.2 with hx|hx|hx|hx
    · simp only [branch_ok h hr hm he p.1 q.1 ⟨hp.1,hq.1,hx⟩,Bool.false_and]
    · simp only [branch_ok h hr hm he p.1 q.2 ⟨hp.1,hq.2.1,hx⟩,Bool.and_false,Bool.false_and]
    · simp only [branch_ok h hr hm he p.2 q.1 ⟨hp.2.1,hq.1,hx⟩,Bool.and_false,Bool.false_and]
    · simp only [branch_ok h hr hm he p.2 q.2 ⟨hp.2.1,hq.2.1,hx⟩,Bool.and_false]

lemma in_build {x y : ℕ} (h : y ∈ build L x) : (x,y) ∈ L ∨ (y,x) ∈ L := by
  induction L with
  | nil => exact (notMem_empty _ h).elim
  | cons p L ih =>
    change y ∈ link (build L) p.1 p.2 x at h
    obtain ⟨a,b⟩ := p
    simp only [link] at h
    simp only [List.mem_cons,Prod.mk.injEq]
    grind

lemma Represents.min_size (hc : d.Represents L) : 10 ≤ L.length := by
  let g := fun p : Edge => (d.f p.1,d.f p.2)
  have hm : Covers d.M.R (L.map g) := by
    intro i j hij
    obtain ⟨p,hp,hp'⟩ := hc _ _ hij
    rcases hp' with he|he
    · exact .inl (List.mem_map.mpr ⟨p,hp,Prod.ext he.1 he.2⟩)
    · exact .inr (List.mem_map.mpr ⟨p,hp,Prod.ext he.1 he.2⟩)
  simpa only [List.length_map] using (d.M.bad _ hm).1

/-- The only invariant on the still undecided suffix is coverage. A repeated
candidate or either orientation of an old edge may therefore be skipped. -/
theorem scan_ok (h : d.Fits A d.M.A) (hm : Mirror A) (hl : d.Holds L)
    (hc : d.Represents (L ++ P)) (hv : ∀ q ∈ P, d.live q.1 ∧ d.live q.2) :
    scan r P A L = false := by
  induction P generalizing A L with
  | nil =>
    rw [List.append_nil] at hc
    exact reject h hl hc
  | cons p P ih =>
    have hs := hc.min_size
    rw [List.length_append,List.length_cons] at hs
    have ht : ∀ q ∈ P, d.live q.1 ∧ d.live q.2 :=
      fun q hq => hv q (List.mem_cons_of_mem _ hq)
    change select r P.length p (scan r P) A L = false
    rw [select,ite_eq_right (show ¬L.length + P.length + 1 < 10 by omega)]
    by_cases keep : d.Represents (L ++ P)
    · rw [ih h hm hl keep ht,Bool.false_and]
    have need : d.Marked p ∧ p.2 ∉ build L p.1 := by
      by_contra hn
      apply keep
      intro x y hy
      obtain ⟨q,hq,he⟩ := hc _ _ hy
      rcases List.mem_append.mp hq with hq|hq
      · exact ⟨q,List.mem_append_left _ hq,he⟩
      rcases List.mem_cons.mp hq with heq|hq
      · subst p
        obtain ⟨hx,hy'⟩ := hv q List.mem_cons_self
        have hq : d.Marked q := by
          refine ⟨hx,hy',?_⟩
          rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact hy
          exact d.M.flip hy
        have ht' : q.2 ∈ build L q.1 := Classical.byContradiction fun he' => hn ⟨hq,he'⟩
        rcases in_build ht' with hh|hh
        · exact ⟨q,List.mem_append_left _ hh,he⟩
        exact ⟨(q.2,q.1),List.mem_append_left _ hh,he.elim
          (fun h' => .inr h'.symm) (fun h' => .inl h'.symm)⟩
      exact ⟨q,List.mem_append_right _ hq,he⟩
    have hr : d.Fits (build L) d.M.R := build_ok d.M.flip hl
    have hmark := h.choose hr hm (mirror_build L) need.1 need.2
    have hl' : d.Holds (p :: L) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact need.1
      exact hl q hq
    have hc' : d.Represents ((p::L) ++ P) := by
      intro x y hy
      obtain ⟨q,hq,he⟩ := hc _ _ hy
      refine ⟨q,?_,he⟩
      simp only [List.mem_append,List.mem_cons] at hq ⊢
      tauto
    have hk (B : Table) (hb : d.Fits B d.M.A) (hm' : Mirror B) :
        scan r P B (p::L) = false := ih hb hm' hl' hc' ht
    rw [ite_eq_left hmark,propagate_ok (build_ok d.M.flip hl') need.1 hl hk
      (h.linked d.M.rev (marked_present need.1)) (hm.join _ _),Bool.and_false]

end View
end ErdosNesetrilDelta4.Appendix.Tree
