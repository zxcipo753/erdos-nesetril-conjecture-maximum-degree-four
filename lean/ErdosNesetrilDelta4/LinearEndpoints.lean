module

public import ErdosNesetrilDelta4.Restriction

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Q : Finset G.edgeSet}

def endpoints (Q : Finset G.edgeSet) := Q.biUnion fun e => e.val.toFinset

lemma endpoint {x : V} : x ∈ endpoints Q ↔ ∃ e ∈ Q, x ∈ e.val := by
  simp only [endpoints,mem_biUnion,Sym2.mem_toFinset]

lemma endpoints_count :
    (∑ x ∈ endpoints Q, (incident Q x).card) = 2 * Q.card := by
  have flip : (∑ x ∈ endpoints Q, (incident Q x).card) =
      ∑ e ∈ Q, ((endpoints Q).filter fun x => x ∈ e.val).card := by
    simpa only [sum_boole,Nat.cast_id,incident] using
      (sum_comm (s := endpoints Q) (t := Q)
        (f := fun x (e : G.edgeSet) => if x ∈ e.val then (1 : ℕ) else 0))
  rw [flip]
  have two (e : G.edgeSet) (he : e ∈ Q) :
      ((endpoints Q).filter fun x => x ∈ e.val).card = 2 := by
    have eq : (endpoints Q).filter (fun x => x ∈ e.val) = e.val.toFinset := by
      ext x
      rw [mem_filter,Sym2.mem_toFinset]
      exact and_iff_right_of_imp fun h => endpoint.mpr ⟨e,he,h⟩
    rw [eq]
    obtain ⟨a,b,h,rfl⟩ := site_cases e
    change s(a,b).toFinset.card = 2
    rw [Sym2.toFinset_mk_eq,card_pair h.ne]
  rw [sum_congr rfl two,sum_const,smul_eq_mul,mul_comm]

def doubles (Q : Finset G.edgeSet) := (endpoints Q).filter fun x => (incident Q x).card = 2

lemma doubles_count (hr : ∀ x, (incident Q x).card ≤ 2) :
    (endpoints Q).card + (doubles Q).card = 2 * Q.card := by
  have one (x : V) (hx : x ∈ endpoints Q) : (incident Q x).card =
      1 + (if (incident Q x).card = 2 then 1 else 0) := by
    obtain ⟨e,he,hm⟩ := endpoint.mp hx
    have hp : 0 < (incident Q x).card := card_pos.mpr ⟨e,mem_incident.mpr ⟨he,hm⟩⟩
    have := hr x
    split <;> omega
  have h := endpoints_count (Q := Q)
  rw [sum_congr rfl one,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole] at h
  exact h

variable [Fintype V] [DecidableRel G.Adj]

/-- A vertex of red degree two can occur in at most six red rims.
The four neighboring vertices supply at most eight incidences, two of
which go back to the vertex itself. -/
lemma rim_frequency (hd : ∀ v, G.degree v ≤ 4) (hr : ∀ x, (incident Q x).card ≤ 2)
    {x : V} (hx : x ∈ doubles Q) : (Q.filter fun e => x ∈ rim e).card ≤ 6 := by
  let T := Q.filter fun e => x ∈ rim e
  have dis : Disjoint T (incident Q x) := disjoint_left.mpr fun _ ht hi =>
    (mem_rim.mp (mem_filter.mp ht).2).1 (mem_incident.mp hi).2
  have sub : T ∪ incident Q x ⊆ (G.neighborFinset x).biUnion (incident Q) := by
    intro e he
    rcases mem_union.mp he with ht|hi
    · obtain ⟨he,hm⟩ := mem_filter.mp ht
      obtain ⟨_,y,hy,ha⟩ := mem_rim.mp hm
      exact mem_biUnion.mpr ⟨y,(G.mem_neighborFinset _ _).mpr ha.symm,
        mem_incident.mpr ⟨he,hy⟩⟩
    · obtain ⟨he,hm⟩ := mem_incident.mp hi
      obtain ⟨y,ha,rfl⟩ := Hub.edge_at hm
      exact mem_biUnion.mpr ⟨y,(G.mem_neighborFinset _ _).mpr ha,
        mem_incident.mpr ⟨he,Sym2.mem_mk_right _ _⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 2 (fun y _ => hr y))
  rw [card_union_of_disjoint dis,(mem_filter.mp hx).2,card_neighborFinset_eq_degree] at bound
  have := hd x
  change T.card ≤ 6
  omega

lemma rim_demand (hd : ∀ v, G.degree v ≤ 4) (hr : ∀ x, (incident Q x).card ≤ 2)
    (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet))
    (e : G.edgeSet) (he : e ∈ Q) : Q.card ≤ 7 + (doubles Q ∩ rim e).card := by
  have sub : Q.erase e ⊆ contacts (conflictGraph G) Q e := by
    intro f hf
    obtain ⟨hne,hf⟩ := mem_erase.mp hf
    exact mem_contacts.mpr ⟨hf,hq he hf hne.symm⟩
  have point (x : V) (_ : x ∈ rim e) :
      (incident Q x).card ≤ 1 + (if x ∈ doubles Q then 1 else 0) := by
    have h := hr x
    by_cases ht : (incident Q x).card = 2
    · obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (incident Q x).card by omega)
      have hx : x ∈ doubles Q := mem_filter.mpr
        ⟨endpoint.mpr ⟨f,(mem_incident.mp hf).1,(mem_incident.mp hf).2⟩,ht⟩
      rw [ite_eq_left hx]
      exact h
    · split <;> omega
  have upper := sum_le_sum point
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,Nat.cast_id,filter_mem_eq_inter,
    inter_comm] at upper
  have := card_le_card sub
  have := card_erase_add_one he
  have := rim_identity e Q
  have := rim_size hd e
  omega

theorem linear_endpoints (hd : ∀ v, G.degree v ≤ 4) (hr : ∀ x, (incident Q x).card ≤ 2)
    (hq : (conflictGraph G).IsClique (Q : Set G.edgeSet)) (ht : 10 ≤ Q.card) :
    (endpoints Q).card ≤ 15 := by
  have lower := sum_le_sum (rim_demand hd hr hq)
  have upper := sum_le_sum (s := doubles Q) (fun x hx => rim_frequency hd hr hx)
  have flip : (∑ e ∈ Q, (doubles Q ∩ rim e).card) =
      ∑ x ∈ doubles Q, (Q.filter fun e => x ∈ rim e).card := by
    simpa only [sum_boole,Nat.cast_id,filter_mem_eq_inter] using
      (sum_comm (s := Q) (t := doubles Q)
        (f := fun e x => if x ∈ rim e then (1 : ℕ) else 0))
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,flip] at lower
  rw [sum_const,smul_eq_mul] at upper
  have hdbl := doubles_count hr
  have hprod : (10 : ℤ) ≤ Q.card := by exact_mod_cast ht
  have quad : 19 * (Q.card : ℤ) ≤ 90 + (Q.card : ℤ) * Q.card := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hprod) (show (0 : ℤ) ≤ Q.card-9 by omega)]
  have hn : 19 * Q.card ≤ 90 + Q.card * Q.card := by exact_mod_cast quad
  omega

end ErdosNesetrilDelta4.Appendix
