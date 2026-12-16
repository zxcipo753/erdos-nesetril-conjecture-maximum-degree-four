module

public import ErdosNesetrilDelta4.Tests

@[expose] public section

namespace ErdosNesetrilDelta4.Search

variable {W β : Type*} [LinearOrder W]

def rowsOf (L : List W) (f : W → β) : List (W × β) := L.map fun x => (x,f x)

def lookup (L : List (W × β)) (d : β) (x : W) : β :=
  L.foldr (fun p b => if p.1 = x then p.2 else b) d

lemma lookup_rows (L : List W) (f : W → β) (d : β) (x : W) (hx : x ∈ L) :
    lookup (rowsOf L f) d x = f x := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    change (if y = x then f y else lookup (rowsOf L f) d x) = f x
    split
    · rename_i he
      rw [he]
    · rename_i hn
      exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hn))

variable [Fintype W]

/-- Evaluate all entries before constructing the lookup closure. -/
def cache (d : β) (f : W → β) : W → β :=
  let rows := rowsOf (enumeration W) f
  lookup rows d

lemma cache_eq (d : β) (f : W → β) : cache d f = f := by
  funext x
  exact lookup_rows _ _ _ _ (by rw [enumeration,Finset.mem_sort]; exact Finset.mem_univ _)

lemma cache_size (f : W → β) : (rowsOf (enumeration W) f).length = Fintype.card W := by
  rw [rowsOf,List.length_map,enumeration,Finset.length_sort,Finset.card_univ]

end ErdosNesetrilDelta4.Search
