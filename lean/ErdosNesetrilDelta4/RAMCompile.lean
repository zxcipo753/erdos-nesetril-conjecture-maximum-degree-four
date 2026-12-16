module

public import ErdosNesetrilDelta4.RAMOutput

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

open Cost Block

/-- A single block, including input relocation and writeback. The same
physical scalar and pointer suffice for every free name of the closed query. -/
theorem Reads.machine {F : Input → Vector} (h : Reads F) :
    ∃ P : Program, ∃ A k : ℕ, ∀ m, Bits m → ∃ t ≤ A*(m 0+1)^k,
      let out := run P t ⟨0,m⟩
      P.length ≤ out.pc ∧ Written out.mem 1 (pad (m 0)) (F (encoded m)) := by
  obtain ⟨S,build,_⟩ := h.compile
  obtain ⟨p,c,l,hl,hp⟩ := build layout 6 layout_free
  obtain ⟨q,hq⟩ := initialize_input l hl.le S
  let I := {m : Mem // Bits m}
  let post := fun (m : I) u => Written u 1 (pad (m.val 0)) (F (encoded m.val))
  have cert : Compiles (fun m : I => m.val 0) Subtype.val post := by
    refine ⟨(q.seq p).seq output,entryCost l + c.comp padded + (num 11*padded + num 50),?_⟩
    rintro ⟨m,hm⟩
    obtain ⟨a,ha,matchA,ea,sa⟩ := hq m hm
    obtain ⟨b,hb,fr,_,table⟩ := hp l le_rfl (encoded m) a matchA
    rw [sa] at table
    have e : b 0 = pad (m 0) :=
      (fr.keep 0 (by decide) (.inl (by decide))).trans matchA.size
    have g : b 3 = l+1 := (fr.keep 3 (by decide) (.inl (by decide))).trans ea
    obtain ⟨z,hz,done⟩ := output_ok hl.le ((by decide : 4 ≤ 256).trans (pad_floor _)) e g table
    exact ⟨z,(ha.seq hb).seq hz,done⟩
  obtain ⟨P,A,k,hP⟩ := cert.program
  exact ⟨P,A,k,fun m hm => hP ⟨m,hm⟩⟩

end ErdosNesetrilDelta4.RAM
