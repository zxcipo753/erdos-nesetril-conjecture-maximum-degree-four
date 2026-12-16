module

public import ErdosNesetrilDelta4.Computation

@[expose] public section

namespace ErdosNesetrilDelta4.RAM

abbrev Mem := ℕ → ℕ
def put (m : Mem) (i v : ℕ) : Mem := Function.update m i v

@[simp] lemma put_eq (m : Mem) (i v : ℕ) : put m i v i = v := Function.update_self _ _ _

lemma put_ne {i j : ℕ} (h : i ≠ j) (m : Mem) (v : ℕ) : put m j v i = m i :=
  Function.update_of_ne h _ _

lemma put_twice (m : Mem) (i v w : ℕ) : put (put m i v) i w = put m i w := by
  funext j
  by_cases h : j = i
  · subst j; simp
  simp only [put_ne h]

/-- Absolute jump targets depend on the entry address. The length does not. -/
structure Block where
  width : ℕ
  emit : ℕ → Program
  size : ∀ pc, (emit pc).length = width

def Located (P : Program) (atPC : ℕ) (L : Program) : Prop :=
  ∀ i < L.length, P[atPC+i]? = L[i]?

namespace Located

variable {P X Y : Program} {pc : ℕ}

lemma left (h : Located P pc (X ++ Y)) : Located P pc X := by
  intro i hi
  rw [h i (by rw [List.length_append]; omega),List.getElem?_append_left hi]

lemma right (h : Located P pc (X ++ Y)) : Located P (pc+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

lemma first {a : Instruction} (h : Located P pc [a]) : P[pc]? = some a := by
  simpa using h 0 (by simp)

end Located

/-- The budget includes the control instructions. No assumption is made on
the text surrounding the block, or on whether it eventually halts. -/
def Goes (P : Program) (s t : Machine) (b : ℕ) : Prop :=
  ∃ k ≤ b, run P k s = t

namespace Goes

variable {P : Program} {s t u : Machine} {a b c : ℕ}

lemma refl (P : Program) (s : Machine) : Goes P s s 0 := ⟨0,le_rfl,rfl⟩
lemma one (h : step P s = t) : Goes P s t 1 := ⟨1,le_rfl,h⟩
lemma weaken (h : Goes P s t a) (he : a ≤ b) : Goes P s t b := by
  obtain ⟨k,hk,hr⟩ := h
  exact ⟨k,hk.trans he,hr⟩
lemma chain (h : Goes P s t a) (k : Goes P t u b) : Goes P s u (a+b) := by
  obtain ⟨i,hi,ht⟩ := h
  obtain ⟨j,hj,hu⟩ := k
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [Nat.add_comm,run_add,ht,hu]⟩

lemma jump {pc i y n : ℕ} {m : Mem} (h : P[pc]? = some (.ifZero i y n)) :
    Goes P ⟨pc,m⟩ ⟨if m i = 0 then y else n,m⟩ 1 := by
  apply one
  simp only [step,h]

lemma goto {pc i j : ℕ} (m : Mem) (h : P[pc]? = some (.ifZero i j j)) :
    Goes P ⟨pc,m⟩ ⟨j,m⟩ 1 := by
  simpa only [ite_self] using jump (m := m) h

end Goes

namespace Block

def empty : Block := ⟨0,fun _ => [],fun _ => rfl⟩
def unit (a : Instruction) : Block := ⟨1,fun _ => [a],fun _ => rfl⟩

def seq (p q : Block) : Block where
  width := p.width + q.width
  emit pc := p.emit pc ++ q.emit (pc+p.width)
  size pc := by rw [List.length_append,p.size,q.size]

/-- The zero arm skips the other arm using one unconditional jump. -/
def cond (i : ℕ) (p q : Block) : Block where
  width := 1 + p.width + 1 + q.width
  emit pc := (([.ifZero i (pc+1) (pc+1+p.width+1)] ++
    p.emit (pc+1)) ++ [.ifZero i (pc+1+p.width+1+q.width) (pc+1+p.width+1+q.width)]) ++
    q.emit (pc+1+p.width+1)
  size pc := by simp only [List.length_append,List.length_cons,List.length_nil,p.size,q.size]

/-- The body owns the progress argument, so it may decrement the guard
before using it as an array index. -/
def loop (i : ℕ) (p : Block) : Block where
  width := 1 + p.width + 1
  emit pc := ([.ifZero i (pc+1+p.width+1) (pc+1)] ++
    p.emit (pc+1)) ++ [.ifZero i pc pc]
  size pc := by simp only [List.length_append,List.length_cons,List.length_nil,p.size]

def Runs (p : Block) (m m' : Mem) (b : ℕ) : Prop :=
  ∀ P pc, Located P pc (p.emit pc) → Goes P ⟨pc,m⟩ ⟨pc+p.width,m'⟩ b

variable {p q : Block} {m n t : Mem} {a b i j : ℕ}

lemma skip (m : Mem) : empty.Runs m m 0 := fun P pc _ => Goes.refl P ⟨pc,m⟩

lemma Runs.weaken (h : p.Runs m n a) (hb : a ≤ b) : p.Runs m n b :=
  fun P pc hl => (h P pc hl).weaken hb

lemma Runs.seq (h : p.Runs m n a) (g : q.Runs n t b) : (p.seq q).Runs m t (a+b) := by
  intro P pc atp
  change Located P pc (p.emit pc ++ q.emit (pc+p.width)) at atp
  have hq := atp.right
  rw [p.size] at hq
  change Goes _ _ ⟨pc+(p.width+q.width),t⟩ _
  rw [← Nat.add_assoc]
  exact (h _ _ atp.left).chain (g _ _ hq)

lemma Runs.onZero (h : p.Runs m n a) (q : Block) (hz : m i = 0) :
    (cond i p q).Runs m n (a+2) := by
  intro P pc hl
  change Located P pc ((([Instruction.ifZero i (pc+1) (pc+1+p.width+1)] ++
    p.emit (pc+1)) ++ [Instruction.ifZero i (pc+1+p.width+1+q.width) (pc+1+p.width+1+q.width)]) ++
    q.emit (pc+1+p.width+1)) at hl
  have test := Goes.jump (m := m) hl.left.left.left.first
  rw [ite_eq_left hz] at test
  have body := h P (pc+1) hl.left.left.right
  have endAt := hl.left.right
  rw [List.length_append,p.size,← Nat.add_assoc] at endAt
  have jump := Goes.goto n endAt.first
  change Goes _ _ ⟨pc+(1+p.width+1+q.width),n⟩ _
  rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact ((test.chain body).chain jump).weaken (by omega)

lemma Runs.onPos (h : q.Runs m n a) (p : Block) (hz : m i ≠ 0) :
    (cond i p q).Runs m n (a+2) := by
  intro P pc hl
  change Located P pc ((([Instruction.ifZero i (pc+1) (pc+1+p.width+1)] ++
    p.emit (pc+1)) ++ [Instruction.ifZero i (pc+1+p.width+1+q.width) (pc+1+p.width+1+q.width)]) ++
    q.emit (pc+1+p.width+1)) at hl
  have test := Goes.jump (m := m) hl.left.left.left.first
  rw [ite_eq_right hz] at test
  have blockAt := hl.right
  simp only [List.length_append,List.length_cons,List.length_nil,p.size,Nat.zero_add] at blockAt
  rw [← Nat.add_assoc,← Nat.add_assoc] at blockAt
  change Goes _ _ ⟨pc+(1+p.width+1+q.width),n⟩ _
  rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact (test.chain (h _ _ blockAt)).weaken (by omega)

lemma loop_done (p : Block) (hz : m i = 0) : (loop i p).Runs m m 1 := by
  intro P pc hl
  change Located P pc (([Instruction.ifZero i (pc+1+p.width+1) (pc+1)] ++
    p.emit (pc+1)) ++ [Instruction.ifZero i pc pc]) at hl
  have test := Goes.jump (m := m) hl.left.left.first
  rw [ite_eq_left hz] at test
  change Goes _ _ ⟨pc+(1+p.width+1),m⟩ _
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact test

lemma Runs.again (h : p.Runs m n a) (hz : m i ≠ 0) (g : (loop i p).Runs n t b) :
    (loop i p).Runs m t (a+2+b) := by
  intro P pc hl
  change Located P pc (([Instruction.ifZero i (pc+1+p.width+1) (pc+1)] ++
    p.emit (pc+1)) ++ [Instruction.ifZero i pc pc]) at hl
  have test := Goes.jump (m := m) hl.left.left.first
  rw [ite_eq_right hz] at test
  have ht := hl.right
  simp only [List.length_append,List.length_cons,List.length_nil,p.size] at ht
  rw [← Nat.add_assoc] at ht
  have body := h P (pc+1) hl.left.right
  have path := ((test.chain body).chain (Goes.goto n ht.first)).chain (g P pc hl)
  exact path.weaken (by omega)

lemma Runs.finish (h : p.Runs m n a) :
    ∃ s ≤ a, run (p.emit 0) s ⟨0,m⟩ = ⟨(p.emit 0).length,n⟩ := by
  have hp : Located (p.emit 0) 0 (p.emit 0) := fun i _ => by rw [zero_add]
  rw [p.size,← Nat.zero_add p.width]
  exact h _ _ hp

end Block
end ErdosNesetrilDelta4.RAM
