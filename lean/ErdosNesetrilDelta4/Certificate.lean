module

public import ErdosNesetrilDelta4.FastCert2ClearA
public import ErdosNesetrilDelta4.FastCert2ClearB
public import ErdosNesetrilDelta4.FastCert2Chord
public import ErdosNesetrilDelta4.FastCert3
public import ErdosNesetrilDelta4.FastCert4

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Tree

open Finset SimpleGraph ErdosNesetrilDelta4.Appendix.Fast

theorem two_clear (n : Fin 64) : fTest 2 false n = true := by
  by_cases h : n.val < 32
  · have h1 := two_clear_lo ⟨n.val, h⟩
    exact h1
  · have h2 := two_clear_hi ⟨n.val - 32, by omega⟩
    have heq : (⟨(n.val - 32) + 32, by omega⟩ : Fin 64) = n := Fin.ext (by dsimp; omega)
    rwa [heq] at h2

lemma valid (b : Board) (hl : 2 ≤ b.r) (hh : b.r ≤ 4)
    (hc : b.chord = true → b.r = 2) (hd : b.doubles ⊆ pairs.toFinset)
    (hr : Reduced b.r b.doubles) : fCheck b = true := by
  obtain ⟨r, c, D⟩ := b
  change 2 ≤ r at hl
  change r ≤ 4 at hh
  change c = true → r = 2 at hc
  have ok (i : Fin 64) : fTest r c i = true := by
    cases c with
    | true => rw [hc rfl]; exact two_chord i
    | false =>
      rcases (show r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl
      · exact two_clear i
      · exact three_clear i
      · exact four_clear i
  have he := ok ⟨flags D, small_flags D⟩
  simp only [fTest, flags_inverse D hd, ite_eq_left hr] at he
  exact he

theorem impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Q : Finset G.edgeSet}
    (h : Obstruction G Q) : False := by
  obtain ⟨r, hl, hh, M, v, hv⟩ := model_of_bad h
  obtain ⟨x, hx, hf, ht, hn⟩ := M.ready v hv
  obtain ⟨p⟩ := make_root M.pad.pad x hx hf ht hl hh
  obtain ⟨q, hq⟩ := p.minimal
  obtain ⟨u⟩ := q.pack hn
  have chord : q.data.chord = true → q.data.r = 2 :=
    fun hc => (q.chord_only (of_decide_eq_true hc)).1
  have ok := valid q.data hl hh chord (filter_subset _ _) hq
  rw [fast_fails u] at ok
  contradiction

end ErdosNesetrilDelta4.Appendix.Tree
