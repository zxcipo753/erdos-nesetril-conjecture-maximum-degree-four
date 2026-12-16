module

public import ErdosNesetrilDelta4.States

@[expose] public section

namespace ErdosNesetrilDelta4

open SimpleGraph Finset
open scoped Classical

variable {W : Type*} {t : ℕ} {D : SimpleGraph W} {U A P C R : Finset W}
  {x y : W} {B : Groups W t} {i : Fin t}

/-- A tight group and its uniquely determined path before rotation. -/
structure Tight (D : SimpleGraph W) (x : W) (A P : Finset W) : Prop where
  part : Piece D A P
  both : contacts D P x = contacts D A x
  two : (contacts D A x).card = 2

lemma Tight.nonempty (h : Tight D x A P) : (contacts D P x).Nonempty :=
  card_pos.mp (by rw [h.both,h.two]; decide)

lemma Tight.unique {Q : Finset W} (h : Tight D x A P) (h' : Tight D x A Q) : P = Q := by
  obtain ⟨z,hz⟩ := h.nonempty
  have hz' := hz
  rw [h.both,← h'.both] at hz'
  exact h.part.same h'.part (mem_contacts.mp hz).1 (mem_contacts.mp hz').1

variable [DecidableEq W]

lemma Tight.isolated (h : Tight D x A P) (hx : x ∉ A) :
    Apart D (insert x P) (A \ P) := by
  intro a ha b hb
  rcases mem_insert.mp ha with he | hp
  · subst a
    obtain ⟨hb,hnb⟩ := mem_sdiff.mp hb
    refine ⟨fun eq => hx (eq.symm ▸ hb),?_⟩
    intro hab
    have hm : b ∈ contacts D A x := mem_contacts.mpr ⟨hb,hab⟩
    rw [← h.both] at hm
    exact hnb (mem_contacts.mp hm).1
  · exact h.part.apart hp hb

lemma Tight.enlarged (h : Tight D x A P) (hx : x ∉ A) :
    Piece D (insert x A) (insert x P) := by
  obtain ⟨z,hz⟩ := h.nonempty
  obtain ⟨hz,hxz⟩ := mem_contacts.mp hz
  have hl := h.part.toLinked.insert_adj hz hxz
  have eq : insert x A = insert x P ∪ (A \ P) := by
    rw [insert_union,union_sdiff_of_subset h.part.sub]
  rw [eq]
  exact (h.isolated hx).lift ⟨hl,Subset.rfl,fun _ _ _ _ h' _ => h'⟩

lemma Apart.erase_left (h : Apart D C R) (y : W) : Apart D (C.erase y) R :=
  fun _ ha _ hb => h (mem_erase.mp ha).2 hb

lemma Apart.split_erase (h : Apart D C R) (hy : y ∈ C) :
    (C ∪ R).erase y = C.erase y ∪ R := by
  have hnot : y ∉ R := fun hr => (h hy hr).1 rfl
  ext z
  simp only [mem_erase,mem_union]
  grind

lemma Apart.split_cost (h : Apart D C R) (hy : y ∈ C) :
    firstCost D ((C ∪ R).erase y) = firstCost D (C.erase y) + firstCost D R ∧
    edgesIn D ((C ∪ R).erase y) = edgesIn D (C.erase y) + edgesIn D R := by
  rw [h.split_erase hy]
  unfold firstCost
  rw [(h.erase_left _).edges_union,(h.erase_left _).bonus_union]
  omega

lemma State.has_path (h : State D U x B) (ht : 1 ≤ t)
    (hn : ¬ ∃ c : W → Fin (2*t), ProperOn D U c)
    (hd : (contacts D (B i) x).card = 2) : ∃ P, Tight D x (B i) P := by
  obtain ⟨P,hP,he,_⟩ := blocked_path (h.bi i) (h.free i) (h.blocked ht hn i) hd
  exact ⟨P,mem_pieces.mp hP,he,hd⟩

def rotated (B : Groups W t) (i : Fin t) (x y : W) :=
  Function.update B i ((insert x (B i)).erase y)

def shifted (B : Groups W t) (i j : Fin t) (x : W) :=
  Function.update (Function.update B i (insert x (B i))) j ((B j).erase x)

def NoGain (D : SimpleGraph W) (B A : Groups W t) : Prop :=
  Best (total (firstCost D) B) (total (edgesIn D) B)
    (total (firstCost D) A) (total (edgesIn D) A)

/-- Local comparisons only. These are indexed by at most two vertices
and two group indices per test. -/
structure Calm (D : SimpleGraph W) (U : Finset W) (x : W) (B : Groups W t) : Prop
    extends State D U x B where
  blocked : ∀ i, ¬BipartiteOn D (insert x (B i))
  exchange : ∀ i y, State D U y (rotated B i x y) → NoGain D B (rotated B i x y)
  relocate : ∀ i y j z, State D U y (shifted (rotated B i x y) i j z) →
    NoGain D B (shifted (rotated B i x y) i j z)

lemma Optimal.calm (h : Optimal D U x B) (ht : 1 ≤ t)
    (hn : ¬ ∃ c : W → Fin (2*t), ProperOn D U c) : Calm D U x B :=
  ⟨h.toState,h.toState.blocked ht hn,fun _ _ ha => h.best ha,fun _ _ _ _ ha => h.best ha⟩

lemma Calm.has_path (h : Calm D U x B) (hd : (contacts D (B i) x).card = 2) :
    ∃ P, Tight D x (B i) P := by
  obtain ⟨P,hP,he,_⟩ := blocked_path (h.bi i) (h.free i) (h.blocked i) hd
  exact ⟨P,mem_pieces.mp hP,he,hd⟩

/-- The local minimum follows by replacing only the chosen group.
The complement of the component cancels in both coordinates. -/
lemma Calm.component_best (h : Calm D U x B)
    (he : insert x (B i) = C ∪ R) (hap : Apart D C R) (hx : x ∈ C) (hr : BipartiteOn D R)
    (hy : y ∈ C) (hb : BipartiteOn D (C.erase y)) :
    Best (firstCost D (C.erase x)) (edgesIn D (C.erase x))
      (firstCost D (C.erase y)) (edgesIn D (C.erase y)) := by
  have hm : y ∈ insert x (B i) := he.symm ▸ mem_union_left _ hy
  have hb' : BipartiteOn D ((insert x (B i)).erase y) := by
    rw [he,hap.split_erase hy]
    exact (hap.erase_left _).bipartite_union hb hr
  have ha := h.toState.rotate i hm hb'
  have hbest := h.exchange i y ha
  unfold NoGain rotated at hbest
  have he₁ := total_update (firstCost D) B i ((insert x (B i)).erase y)
  have he₂ := total_update (edgesIn D) B i ((insert x (B i)).erase y)
  have ex := hap.split_cost hx
  have ey := hap.split_cost hy
  rw [← he,erase_insert (h.free i)] at ex
  rw [← he] at ey
  unfold Best at hbest ⊢
  omega

/-- Testing every single exchange is enough to certify the isolated circuit. -/
theorem Calm.rotation (h : Calm D U x B)
    (hp : Tight D x (B i) P) :
    Piece D (insert x (B i)) (insert x P) ∧ OddCircuit D (insert x P) ∧
      ∀ y ∈ insert x P, State D U y (rotated B i x y) ∧
        potential D (rotated B i x y) = potential D B ∧
        Tight D y (rotated B i x y i) ((insert x P).erase y) := by
  let C := insert x P
  let R := B i \ P
  have hx : x ∈ C := mem_insert_self _ _
  have hf := h.free i
  have hnx : x ∉ P := fun k => hf (hp.part.sub k)
  have he : insert x (B i) = C ∪ R := by
    unfold C R
    rw [insert_union,union_sdiff_of_subset hp.part.sub]
  have hap : Apart D C R := hp.isolated hf
  have hc : Piece D (insert x (B i)) C := hp.enlarged hf
  have hr : BipartiteOn D R := (h.bi i).mono sdiff_subset
  have hnc : ¬BipartiteOn D C := by
    intro hbi
    apply h.blocked i
    rw [he]
    exact hap.bipartite_union hbi hr
  have hbx : BipartiteOn D (C.erase x) := by
    unfold C
    rw [erase_insert hnx]
    exact (h.bi i).mono hp.part.sub
  have hd : (contacts D C x).card = 2 := by
    rw [← hc.contacts_eq hx,contacts_same_of_miss _ _ D.irrefl,hp.two]
  have hall := rotation_closure hc.toLinked hnc hx hbx hd
    (fun _ hy hb => h.component_best he hap hx hr hy hb)
  have odd := (circuit_after_deletion hc.toLinked (fun z hz => (hall z hz).2.1) hx hnc hbx).1
  refine ⟨hc,odd,?_⟩
  intro y hy
  obtain ⟨hb,hd',hfirst,hedge⟩ := hall y hy
  have hy' := hc.sub hy
  have hby : BipartiteOn D ((insert x (B i)).erase y) := by
    rw [he,hap.split_erase hy]
    exact (hap.erase_left _).bipartite_union hb hr
  have ha := h.toState.rotate i hy' hby
  have ex := hap.split_cost hx
  have ey := hap.split_cost hy
  rw [← he,erase_insert hf] at ex
  rw [← he] at ey
  have h₁ : total (firstCost D) (rotated B i x y) = total (firstCost D) B := by
    unfold rotated
    have := total_update (firstCost D) B i ((insert x (B i)).erase y)
    omega
  have h₂ : total (edgesIn D) (rotated B i x y) = total (edgesIn D) B := by
    unfold rotated
    have := total_update (edgesIn D) B i ((insert x (B i)).erase y)
    omega
  refine ⟨ha,Prod.ext h₁ h₂,?_⟩
  unfold rotated
  rw [Function.update_self]
  have hlink := blocked_linked hc.toLinked hy hnc hb hd'
  have hpart : Piece D ((insert x (B i)).erase y) (C.erase y) := by
    rw [he,hap.split_erase hy]
    exact (hap.erase_left _).lift ⟨hlink,Subset.rfl,fun _ _ _ _ k _ => k⟩
  exact ⟨hpart,by rw [erase_self_contacts,erase_self_contacts,hc.contacts_eq hy],
    by rw [erase_self_contacts,hc.contacts_eq hy,hd']⟩

/-- Lemma 3. The component is a connected, induced odd circuit. Every choice
of its omitted vertex preserves feasibility and both minimum coordinates. -/
theorem optimal_rotation (h : Optimal D U x B) (ht : 1 ≤ t)
    (hn : ¬ ∃ c : W → Fin (2*t), ProperOn D U c)
    (hp : Tight D x (B i) P) :
    Piece D (insert x (B i)) (insert x P) ∧ OddCircuit D (insert x P) ∧
      ∀ y ∈ insert x P, Optimal D U y (rotated B i x y) ∧
        potential D (rotated B i x y) = potential D B ∧
        Tight D y (rotated B i x y i) ((insert x P).erase y) := by
  obtain ⟨hc,ho,rot⟩ := (h.calm ht hn).rotation hp
  refine ⟨hc,ho,?_⟩
  intro y hy
  obtain ⟨ha,he,ht'⟩ := rot y hy
  exact ⟨h.replace ha (congrArg Prod.fst he) (congrArg Prod.snd he),he,ht'⟩

end ErdosNesetrilDelta4
