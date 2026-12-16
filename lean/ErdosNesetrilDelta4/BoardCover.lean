module

public import ErdosNesetrilDelta4.BoardDecode

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree.Root.Packing

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {r : ℕ} {p : Root V r} (u : Packing p)
  {x y : V} {c d : Column}

noncomputable def options (p : Root V r) := p.data.spokes ++ (p.data.near ++ p.data.far)

def Reached (x y : V) : Prop :=
  ∃ e ∈ options p, (u.view.f e.1 = x ∧ u.view.f e.2 = y) ∨
    (u.view.f e.1 = y ∧ u.view.f e.2 = x)

lemma turn (h : u.Reached x y) : u.Reached y x := by
  obtain ⟨e,he,hh⟩ := h
  exact ⟨e,he,hh.symm⟩

lemma root_case (he : x ∈ p.M.R p.v) : u.Reached p.v x := by
  obtain ⟨i,rfl⟩ := (p.onto x).mp (p.M.sub he)
  exact ⟨(0,row i),List.mem_append_left _ ((p.data.mem_spokes _).mpr
    ⟨i,(p.marked _).mp he,rfl⟩),Or.inl ⟨u.center,u.row_val i⟩⟩

lemma row_case {i : Row} (he : x ∈ p.M.R (p.t i)) (hn : x ≠ p.v) :
    u.Reached (p.t i) x := by
  have hx : p.Outer x := ⟨hn,fun h =>
    p.M.clean he (p.M.rev (p.at_root i)) (p.M.rev h)⟩
  have hi := (p.has i _).mpr (p.M.sub he)
  obtain ⟨z,hz,eq⟩ := u.find_col hx (fun h => (notMem_empty _ (h ▸ hi)).elim)
  rw [← eq,(u.at_col hz).2] at hi
  exact ⟨(row i,col z),List.mem_append_right _ (List.mem_append_left _
    ((p.data.mem_near _).mpr ⟨z,hz,i,hi,rfl⟩)),
      Or.inl ⟨u.row_val _,(u.col_val z).trans eq⟩⟩

lemma far_case (hc : c ∈ p.data.slots) (hd : d ∈ p.data.slots)
    (he : u.readCol d ∈ p.M.R (u.readCol c)) (lt : col c < col d) :
    u.Reached (u.readCol c) (u.readCol d) := by
  obtain ⟨hx,hx'⟩ := u.at_col hc
  obtain ⟨hy,hy'⟩ := u.at_col hd
  have hp : p.data.possible c d := by
    refine ⟨lt,fun i h => ?_,fun i hi hj => ?_⟩
    · rw [← hx',← hy']
      exact p.split_far hx hy he i h
    rw [← hx',p.has] at hi
    rw [← hy',p.has] at hj
    exact p.M.clean he (p.M.rev hi) (p.M.rev hj)
  exact ⟨(col c,col d),List.mem_append_right _ (List.mem_append_right _
    ((p.data.mem_far _).mpr ⟨c,hc,d,hd,hp,rfl⟩)),Or.inl ⟨u.col_val _,u.col_val _⟩⟩

lemma beyond (hx : p.Outer x) (hy : p.Outer y) (he : y ∈ p.M.R x) :
    u.Reached x y := by
  obtain ⟨a,ha,ea⟩ := u.find_col hx fun h => by
    simp only [loose, mem_filter]
    exact ⟨p.group_mem.mpr ⟨hx,h⟩,y,he,hy⟩
  obtain ⟨b,hb,eb⟩ := u.find_col hy fun h => by
    simp only [loose, mem_filter]
    exact ⟨p.group_mem.mpr ⟨hy,h⟩,x,p.M.flip he,hx⟩
  subst x y
  rcases lt_trichotomy (col a) (col b) with ht|ht|ht
  · exact u.far_case ha hb he ht
  · have eq : a = b := Sum.inr.inj (Option.some.inj (code_inj ht))
    subst b
    exact (p.M.loop _ (p.M.sub he)).elim
  exact u.turn (u.far_case hb ha (p.M.flip he) ht)

lemma cover : u.view.Represents (options p) := by
  intro x y he
  change u.Reached x y
  by_cases hx : x = p.v
  · subst x
    exact u.root_case he
  by_cases hy : y = p.v
  · subst y
    exact u.turn (u.root_case (p.M.flip he))
  by_cases ix : x ∈ p.M.A p.v
  · obtain ⟨i,rfl⟩ := (p.onto _).mp ix
    exact u.row_case he hy
  by_cases iy : y ∈ p.M.A p.v
  · obtain ⟨i,rfl⟩ := (p.onto _).mp iy
    exact u.turn (u.row_case (p.M.flip he) hx)
  exact u.beyond ⟨hx,ix⟩ ⟨hy,iy⟩ he

include u in
theorem fails : p.data.check = false := by
  have hn : rows.any (fun i => decide (3 < p.data.chordAt i + p.data.uses i)) ≠ true := by
    intro h
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
    have := of_decide_eq_true hi
    have := p.row_sum i
    omega
  rw [Board.check,ite_eq_right hn]
  refine View.scan_ok u.ready (View.mirror_build _) u.known u.cover ?_
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact ⟨(u.inner _ he).1,(u.inner _ he).2.1⟩
  obtain ⟨a,ha,b,hb,_,rfl⟩ := (p.data.mem_far _).mp he
  exact ⟨u.col_live ha,u.col_live hb⟩

end ErdosNesetrilDelta4.Appendix.Tree.Root.Packing
