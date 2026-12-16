module

public import ErdosNesetrilDelta4.RAMScan

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open scoped Classical

abbrev Planes (α : Type*) (t : ℕ) := Fin t → α → α → Prop

variable {W : Input → Type*} (D : Domain W) {t : ℕ}

def Signals (P : ∀ w, Planes (W w) t) : Prop :=
  ∀ i, D.Binary (fun w => P w i)

def addr (w : Input) (i : Fin t) (x y : W w) :=
  (i.val * D.width w + D.key w x) * D.width w + D.key w y

lemma radix {a b c d n : ℕ} (hb : b < n) (hd : d < n)
    (e : a*n+b = c*n+d) : a = c ∧ b = d := by
  have he : a = c := by
    rcases lt_trichotomy a c with h|h|h
    · have k := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at k
      omega
    · exact h
    have k := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at k
    omega
  subst c
  exact ⟨rfl,by omega⟩

lemma addr_lt (w : Input) (i : Fin t) (x y : W w) :
    D.addr w i x y < t * (D.width w + 1)^2 := by
  have f : i.val * D.width w + D.key w x < t * D.width w := by
    have k := Nat.mul_le_mul_right (D.width w) i.isLt
    rw [Nat.succ_mul] at k
    have := D.lt w x
    omega
  have m := Nat.mul_le_mul_right (D.width w) f
  rw [Nat.succ_mul] at m
  unfold addr
  have := D.lt w y
  exact lt_of_lt_of_le (by omega : _ < t * D.width w * D.width w)
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith))

noncomputable def save (w : Input) (P : Planes (W w) t) (j : ℕ) :=
  bit (∃ i x y, D.addr w i x y = j ∧ P i x y)

def fetch (w : Input) (v : Vector) : Planes (W w) t :=
  fun i x y => v (D.addr w i x y) = 1

lemma fetch_save (w : Input) (P : Planes (W w) t) :
    D.fetch w (D.save w P) = P := by
  funext i x y
  apply propext
  change bit _ = 1 ↔ P i x y
  have hb (p : Prop) : bit p = 1 ↔ p := by by_cases e : p <;> simp [bit,e]
  rw [hb]
  constructor
  · rintro ⟨j,a,b,eq,h⟩
    obtain ⟨f,g⟩ := radix (D.lt w b) (D.lt w y) eq
    obtain ⟨l,m⟩ := radix (D.lt w a) (D.lt w x) f
    rwa [Fin.ext l,D.injective w m,D.injective w g] at h
  exact fun h => ⟨i,x,y,rfl,h⟩

variable {D} {P : ∀ w, Planes (W w) t}

lemma address (i : Fin t) {x y : ∀ w, W w} (a : D.Value x) (b : D.Value y) :
    Easy (fun w => D.addr w i (x w) (y w)) :=
  ((((Easy.const i.val).mul D.size).add a).mul D.size).add b

lemma Signals.save (h : D.Signals P) : Reads (fun w => D.save w (P w)) := by
  intro j hj _
  change Test (fun w => ∃ i x y, D.addr w i x y = j w ∧ P w i x y)
  apply Test.anyFixed
  intro i
  apply D.existsQ
  intro x hx
  apply D.existsQ
  intro y hy
  exact ((address i hx hy).eq hj).both (h i _ hx _ hy)

lemma readSignals (D : Domain W) (space : ∀ w, t * (D.width w + 1)^2 ≤ w.N)
    {F : Input → Vector} (h : Reads F) :
    D.Signals (t := t) (fun w => D.fetch w (F w)) := by
  intro i x hx y hy
  exact (h _ (address i hx hy) (fun w => (D.addr_lt _ _ _ _).trans_le (space w))).eq (.const 1)

/-- A relation can represent a dependent record. On arbitrary memory
contents the decoder is total. Only saved records need round-trip. -/
theorem iterateRecords {X : Input → Type*} {a : Input → ℕ}
    (space : ∀ w, t * (D.width w + 1)^2 ≤ w.N)
    (enc : ∀ w, X w → Planes (W w) t) (dec : ∀ w, Planes (W w) t → X w)
    (inv : ∀ w x, dec w (enc w x) = x)
    (valid : (∀ w, X w) → Prop)
    (writeOK : ∀ x, valid x → D.Signals (fun w => enc w (x w)))
    (readOK : ∀ p, D.Signals p → valid (fun w => dec w (p w)))
    (ha : Easy a) {x : ∀ w, X w} (hx : valid x)
    {step : ∀ w, X w → X w}
    (advanceOne : ∀ y, valid y → valid (fun w => step w (y w))) :
    valid (fun w => (step w)^[a w] (x w)) := by
  let V := fun w j => D.save w (enc w ((step w)^[j] (x w)))
  let G := fun w v => D.save w (enc w (step w (dec w (D.fetch w v))))
  have h : Reads (fun w => V w (a w)) := by
    apply Reads.iteration (V := V) (G := G) ha (writeOK _ hx).save
    · exact fun _ hy => (writeOK _ (advanceOne _ (readOK _ (D.readSignals space hy)))).save
    · intro w j
      simp only [V,G,fetch_save,inv,Function.iterate_succ_apply']
    · intro w j _ i _
      have := w.pos
      unfold V save bit
      split <;> omega
    intro w j i hi
    have hn (l : Fin t) (u v : W w) : D.addr w l u v ≠ i :=
      ((D.addr_lt w l u v).trans_le ((space w).trans hi)).ne
    simp [V,save,bit,hn]
  have ok := readOK _ (D.readSignals space h)
  simpa only [V,fetch_save,inv] using ok

end ErdosNesetrilDelta4.RAM.Domain
