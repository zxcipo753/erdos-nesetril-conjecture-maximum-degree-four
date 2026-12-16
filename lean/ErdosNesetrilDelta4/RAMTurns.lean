module

public import ErdosNesetrilDelta4.RAMSnapshot

@[expose] public section

namespace ErdosNesetrilDelta4.RAM.Domain

open Finset SimpleGraph Snapshot
open scoped Classical ErdosNesetrilDelta4.Search

variable {W : Input → Type*} {D : Domain W}
  [∀ w, Fintype (W w)] [∀ w, LinearOrder (W w)]
  {s : ∀ w, Snapshot (W w)} {A U : ∀ w, Finset (W w)}
  {T : ∀ w, W w → Groups (W w) 10} {B : ∀ w, Groups (W w) 10}

lemma Ordered.scan (ho : D.Ordered)
    {p : ∀ w, Search.Ticket (W w) 10 → Prop} [∀ w, DecidablePred (p w)]
    {f : ∀ w, Search.Ticket (W w) 10 → Snapshot (W w)}
    (hp : D.TicketQ p)
    (hf : ∀ x, D.Value x → ∀ i y, D.Value y → ∀ j z, D.Value z →
      D.Seen (fun w => f w (x w,i,y w,j,z w))) (hs : D.Seen s) :
    D.Seen (fun w =>
      match Search.scan (Search.tickets (W w) 10) (p w) with
      | some q => f w q
      | none => s w) := by
  intro k a ha b hb
  let q := fun w v => plane (f w v) k (a w) (b w)
  have hq : D.TicketQ q := fun _ hx i _ hy j _ hz =>
    hf _ hx i _ hy j _ hz k _ ha _ hb
  refine (ho.ticketProbe hp hq (hs k _ ha _ hb)).congr ?_
  intro w
  dsimp only
  rw [probe_scan]
  cases Search.scan (Search.tickets (W w) 10) (p w) <;> exact Iff.rfl

variable {H : ∀ w, SimpleGraph (W w)} [∀ w, DecidableRel (H w).Adj]
  {x y z : ∀ w, W w}

lemma Ready.react (r : D.Ready H) (u : D.SetOf U) (ht : D.TableQ T)
    (hx : D.Value x) (i : Fin 10) (hy : D.Value y) (j : Fin 10) (hz : D.Value z) :
    D.Seen (fun w => Search.react (H w) (U w) (T w) (x w,i,y w,j,z w)) := by
  have h := ht _ hx
  have c := h.turn i hx hy
  have e := (h i).insert hx
  unfold Search.react
  dsimp only
  apply Seen.branch (e.bip r.order r.twice r.graph)
  · exact Seen.left (h.update i e)
  apply Seen.branch (r.improves u h hy c)
  · exact Seen.start hy c
  exact Seen.start hy (c.move i j hz)

lemma Ready.grow (r : D.Ready H) (a : D.SetOf A) (ht : D.TableQ T)
    (hx : D.Value x) (i : Fin 10) (hy : D.Value y) (j : Fin 10) (_hz : D.Value z) :
    D.Seen (fun w => Search.growTree (H w) (A w) (T w) (x w,i,y w,j,z w)) := by
  have h := ht _ hx
  have g := (h i).flood r.graph hy
  unfold Search.growTree
  dsimp only
  apply Seen.right (a.union g)
  exact fun _ hv => Parts.branch (g _ hv) (h.turn i hx hv) (ht _ hv)

lemma Ready.tick (r : D.Ready H) (u : D.SetOf U) (hs : D.Seen s) :
    D.Seen (fun w => Search.tick (H w) (U w) (s w)) := by
  have ht := hs.table
  have a := hs.set
  have second := r.order.scan (p := fun w => Search.fresh (H w) (holes (s w)) (groups (s w)))
    (f := fun w => Search.growTree (H w) (holes (s w)) (groups (s w)))
    (r.fresh a ht) (fun _ hx i _ hy j _ hz => r.grow a ht hx i hy j hz) hs
  have first := r.order.scan
    (p := fun w => Search.enabled (H w) (U w) (holes (s w)) (groups (s w)))
    (f := fun w => Search.react (H w) (U w) (groups (s w)))
    (r.enabled u a ht) (fun _ hx i _ hy j _ hz => r.react u ht hx i hy j hz) second
  have e := Seen.branch hs.done hs first
  intro k v hv y hy
  apply (e k _ hv _ hy).congr
  intro w
  dsimp only
  rcases s w with b|⟨a,t⟩
  · simp [finished,Search.tick]
  · have hg : groups (Sum.inr (a, t)) = t := funext fun _ => rfl
    simp only [finished,holes,Search.tick,hg,Sum.isLeft_inr,Sum.elim_inr,Bool.false_eq_true,ite_false]
    refine Iff.of_eq (congrArg (fun z => plane z k (v w) (y w)) ?_)
    cases @Search.scan _ (Search.tickets (W w) 10) (Search.enabled (H w) (U w) a t) _ with
    | some q => rfl
    | none =>
      cases @Search.scan _ (Search.tickets (W w) 10) (Search.fresh (H w) a t) _ <;> rfl

lemma Ready.result (r : D.Ready H) (u : D.SetOf U) (hx : D.Value x)
    (h : D.Parts B) {K : Input → ℕ} (hk : Easy K) :
    D.Parts (fun w => Search.result (H w) (U w) (x w) (B w) (K w)) := by
  have clock : Easy (fun w => Search.turns (Fintype.card (W w)) (K w)) :=
    ((((hk.add (.const 1)).pow 2).mul (D.size.add (.const 1)))).congr fun w => by
      rw [Search.turns,D.size_eq]
  let s := fun w => (Search.tick (H w) (U w))^[Search.turns (Fintype.card (W w)) (K w)]
    (Search.start (x w) (B w))
  have hs : D.Seen s := iterateRecords (X := fun w => Snapshot (W w))
    (step := fun w => Search.tick (H w) (U w))
    (fun w => (Nat.mul_le_mul_right _ (by decide : 16 ≤ 32)).trans (r.space w)) (fun _ => plane)
    (fun w => unpack (D.get w 0)) (fun _ => unpack_plane _) D.Seen
    (fun _ g => g) (fun _ g => unpack_ok g) clock (Seen.start hx h) (fun _ g => r.tick u g)
  have e := Parts.branch hs.done (hs.table _ hx) h
  intro i
  apply (e i).transport
  intro w
  dsimp only
  unfold Search.result
  have hsw : (Search.tick (H w) (U w))^[Search.turns (Fintype.card (W w)) (K w)]
      (Search.start (x w) (B w)) = s w := by
    dsimp only [s]
  rw [hsw]
  cases s w <;> simp [finished,groups]

end ErdosNesetrilDelta4.RAM.Domain
