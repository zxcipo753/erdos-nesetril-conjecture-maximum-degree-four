module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset

variable {V : Type*}

/-- The connector may be any edge of the host, even if its site is inactive. -/
def conflictGraph (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e f := e ≠ f ∧ ∃ a ∈ e.val, ∃ b ∈ f.val, a = b ∨ G.Adj a b
  symm := ⟨by
    rintro e f ⟨h, a, ha, b, hb, hab⟩
    exact ⟨h.symm, b, hb, a, ha, hab.imp Eq.symm (fun h' => h'.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance conflictDec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (conflictGraph G).Adj := by
  intro e f
  change Decidable (e ≠ f ∧ ∃ x ∈ e.val, ∃ y ∈ f.val, x = y ∨ G.Adj x y)
  infer_instance

open scoped Classical

variable {G : SimpleGraph V}

/-- An edge with named endpoints, as a site. -/
def site {u v : V} (h : G.Adj u v) : G.edgeSet := ⟨s(u,v), h⟩

lemma site_swap {u v : V} (h : G.Adj u v) : site h.symm = site h :=
  Subtype.ext Sym2.eq_swap

lemma site_eq_iff {u v x y : V} {h : G.Adj u v} {k : G.Adj x y} :
    site h = site k ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x) :=
  Subtype.ext_iff.trans Sym2.eq_iff

lemma site_cases (e : G.edgeSet) : ∃ (u v : V) (h : G.Adj u v), e = site h := by
  obtain ⟨e, h⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨u, v, h, rfl⟩

lemma site_mem {x u v : V} {h : G.Adj u v} :
    x ∈ (site h).val ↔ x = u ∨ x = v := Sym2.mem_iff

lemma conflict_of_incident {e f : G.edgeSet} {x : V} (h : e ≠ f)
    (he : x ∈ e.val) (hf : x ∈ f.val) : (conflictGraph G).Adj e f :=
  ⟨h, x, he, x, hf, Or.inl rfl⟩

def Triangular (e : G.edgeSet) : Prop := ∃ z, ∀ x ∈ e.val, G.Adj x z

def nonTriangularSites (G : SimpleGraph V) : Set G.edgeSet :=
  {e | ¬ Triangular e}

lemma triangular_iff {u v : V} {h : G.Adj u v} :
    Triangular (site h) ↔ ∃ z, G.Adj u z ∧ G.Adj v z := by
  simp only [Triangular, site, Sym2.ball]

/-- The neighbors of a vertex inside a specified subset. -/
noncomputable def contacts (D : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter (D.Adj x)

lemma mem_contacts {D : SimpleGraph V} {S : Finset V} {x y : V} :
    y ∈ contacts D S x ↔ y ∈ S ∧ D.Adj x y := mem_filter

lemma contacts_mono (D : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) (x : V) :
    contacts D S x ⊆ contacts D T x := filter_subset_filter _ h

lemma contacts_le_degree [Fintype V] (D : SimpleGraph V) [DecidableRel D.Adj]
    (S : Finset V) (x : V) : (contacts D S x).card ≤ D.degree x := by
  rw [← D.card_neighborFinset_eq_degree]
  exact card_le_card fun _ hy => (D.mem_neighborFinset x _).mpr (mem_contacts.mp hy).2

lemma contacts_univ [Fintype V] (D : SimpleGraph V) [DecidableRel D.Adj] (x : V) :
    contacts D univ x = D.neighborFinset x := by
  ext y
  rw [mem_contacts, D.mem_neighborFinset, and_iff_right (mem_univ _)]

lemma contacts_degree_induce [Fintype V] (D : SimpleGraph V) (S : Finset V)
    [DecidableRel (D.induce (S : Set V)).Adj] (x : (S : Set V)) :
    (D.induce (S : Set V)).degree x = (contacts D S x.val).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    exact mem_contacts.mpr ⟨y.property, (SimpleGraph.mem_neighborFinset (D.induce (S : Set V)) x y).mp hy⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hyS, hadj⟩ := mem_contacts.mp hy
    exact ⟨⟨y, hyS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩

lemma contacts_erase [DecidableEq V] (D : SimpleGraph V) (S : Finset V) (x y : V) :
    contacts D (S.erase y) x = (contacts D S x).erase y := by
  ext a
  simp only [mem_contacts, mem_erase, and_assoc]

lemma contacts_insert [DecidableEq V] (D : SimpleGraph V) (S : Finset V) (x y : V)
    (h : D.Adj x y) : contacts D (insert y S) x = insert y (contacts D S x) := by
  ext a
  simp only [mem_contacts, mem_insert]
  grind

end ErdosNesetrilDelta4
