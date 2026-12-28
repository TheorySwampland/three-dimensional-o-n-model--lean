module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching.Index
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! A certificate of a closed segment consists of a word of layer
choices and the exact edge copy used for each step. Opening the ports
preserves all the selected pairs, which are forced by the certificate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Half Copy At Bits place pointing accepts copies)
open scoped Classical

open Current.Field.Pair.Tape (diagram stitch stitch_at stitch_invol orient orient_other other)
open Replica (Ends)
set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {m : E ⊕ V → ℕ}
  {K : V → ℕ} {P : Stitch (At R m)} {e : Marks (At R m) P K}
  {a d : Bits m} {i : V} {k : ℕ}

/-- Recover the assignment from the distinct edge copies in the path. -/
theorem exists_assign {I D : Type} {f : I → D} {n : D → ℕ} (v : I → Copy n)
    (hv : Function.Injective v) (hf : ∀ j, (v j).1 = f j) :
    ∃ u : Assignment f n, ∀ j, index u j = v j := by
  have h (b : D) (j : Slot f b) : ∃ r : Fin (n b), (⟨b,r⟩ : Copy n) = v j.val := by
    obtain ⟨j,hj⟩ := j
    have he := (hf j).trans hj
    change ∃ r : Fin (n b), (⟨b,r⟩ : Copy n) = v j
    clear hj
    subst b
    exact ⟨(v j).2,rfl⟩
  choose r hr using h
  let u : Assignment f n := fun b => ⟨r b,fun j l he => Subtype.ext (hv
    ((hr b j).symm.trans ((congrArg (Sigma.mk b) he).trans (hr b l))))⟩
  exact ⟨u,fun j => hr (f j) ⟨j,rfl⟩⟩

def next (j : Fin k) : Fin k :=
  if hj : j.val + 1 < k then ⟨j.val+1,hj⟩ else ⟨0,Nat.zero_lt_of_lt j.isLt⟩

theorem next_surjective (k : ℕ) : Function.Surjective (next (k := k)) := by
  intro j
  by_cases hj : j.val = 0
  · refine ⟨⟨k-1,by omega⟩,Fin.ext ?_⟩
    simp [next,show ¬(k-1+1<k) by omega,hj]
  · refine ⟨⟨j.val-1,by omega⟩,Fin.ext ?_⟩
    simp [next,show j.val-1+1=j.val by omega]

def anchor (p : Path E k) (u : Assignment (bond p) m) (j : Fin k) : Half m :=
  (index u j,!(primary (p j)))

structure Certified (e : Marks (At R m) P K) (a d : Bits m) (i : V)
    (o : Option (Out e a i)) (p : Path E k) (u : Assignment (bond p) m) : Prop where
  ends : Ends R i (List.ofFn p) i
  empty : o = none ↔ k = 0
  first : ∀ t, o = some t → ∃ j : Fin k, j.val = 0 ∧ anchor p u j = t.val.val.val
  main : ∀ j, a (index u j) = primary (p j)
  auxiliary : ∀ j, d (index u j) = secondary (p j)
  step : ∀ j, (diagram P).step (anchor p u j) = anchor p u (next j)
  clean : ∀ j, internal e (anchor p u j)

variable {p : Path E k} {u : Assignment (bond p) m}
  {o : Option (Out e a i)}

theorem Certified.unique {o' : Option (Out e a i)}
    (h : Certified e a d i o p u) (g : Certified e a d i o' p u) : o = o' := by
  cases o with
  | none => exact (g.empty.mpr (h.empty.mp rfl)).symm
  | some t =>
    cases o' with
    | none => exact h.empty.mpr (g.empty.mp rfl)
    | some w =>
      obtain ⟨j,hj,hj'⟩ := h.first _ rfl
      obtain ⟨l,hl,hl'⟩ := g.first _ rfl
      have he : j = l := Fin.ext (hj.trans hl.symm)
      subst l
      exact congrArg some (Subtype.ext (Subtype.ext (Subtype.ext (hj'.symm.trans hl'))))

private theorem used {w : Half m} (hw : occupied u w.1) :
    ∃ j, w = anchor p u j ∨ w = other (anchor p u j) := by
  obtain ⟨j,hj⟩ := (occupied_iff _ _).mp hw
  have he : w.1 = (anchor p u j).1 := hj.symm
  refine ⟨j,?_⟩
  by_cases hb : w.2 = (anchor p u j).2
  · exact .inl (Prod.ext he hb)
  · exact .inr (Prod.ext he (by
      change w.2 = !(anchor p u j).2
      cases h1 : w.2 <;> cases h2 : (anchor p u j).2 <;> simp_all))

theorem Certified.free (h : Certified e a d i o p u) {w : Half m} (hw : occupied u w.1) :
    clear e w := by
  obtain ⟨j,rfl|rfl⟩ := used hw
  · exact (h.clean j _ rfl).2
  · exact (internal_other _ (h.clean j) _ rfl).2

theorem Certified.reverse (h : Certified e a d i o p u) (j : Fin k) :
    stitch P (anchor p u (next j)) = other (anchor p u j) := by
  have hs : stitch P (other (anchor p u j)) = anchor p u (next j) := h.step j
  rw [← hs,stitch_invol]

theorem Certified.preserved (h : Certified e a d i o p u) {w : Half m}
    (hw : occupied u w.1) : occupied u (stitch P w).1 := by
  obtain ⟨j,rfl|rfl⟩ := used hw
  · obtain ⟨l,rfl⟩ := next_surjective k j
    rw [h.reverse]
    exact (occupied_iff _ _).mpr ⟨l,rfl⟩
  · rw [show stitch P (other (anchor p u j)) = anchor p u (next j) from h.step j]
    exact (occupied_iff _ _).mpr ⟨next j,rfl⟩

theorem Certified.agree {P' : Stitch (At R m)} {e' : Marks (At R m) P' K}
    {a' d' : Bits m} {o' : Option (Out e' a' i)} (h : Certified e a d i o p u) (g : Certified e' a' d' i o' p u)
    {w : Half m} (hw : occupied u w.1) : stitch P w = stitch P' w := by
  obtain ⟨j,rfl|rfl⟩ := used hw
  · obtain ⟨l,rfl⟩ := next_surjective k j
    rw [h.reverse,g.reverse]
  · exact (h.step j).trans (g.step j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end

/-! Following the edge and the subsequent local pairing is a
permutation. Its first return lists distinct physical edge copies
on an internal oriented component. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Half Copy At Bits place pointing accepts copies)
open scoped Classical

open Current.Field.Pair.Tape (diagram stitch stitch_at stitch_none orient other endpoint)
open Replica (Ends)
open Function
set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {m : E ⊕ V → ℕ}
  {K : V → ℕ} {P : Stitch (At R m)} {e : Marks (At R m) P K}
  {a d : Bits m} {i : V} {k : ℕ}

theorem same_place (P : Stitch (At R m)) (h : Half m) :
    place R (stitch P h) = place R h := by
  cases hp : place R h with
  | none => rw [stitch_none P hp,hp]
  | some x =>
    let t : At R m x := ⟨h,hp⟩
    change place R (stitch P t.val) = _
    rw [stitch_at]
    exact ((P x).val t).property

theorem edge_of_internal {h : Half m} (hc : internal e h) :
    ∃ r : E, h.1.1 = Sum.inl r := by
  have h1 := (hc h rfl).1
  have h2 := (internal_other _ hc _ rfl).1
  rcases h with ⟨⟨r|x,j⟩,b⟩
  · exact ⟨r,rfl⟩
  · cases b <;> simp [place,endpoint,other] at h1 h2

theorem tail_bit {h : Half m} (ho : orient a h = false) : h.2 = !(a h.1) := by
  unfold orient at ho
  cases hb : h.2 <;> cases ha : a h.1 <;> simp [hb,ha] at *

theorem endpoints (h : Half m) (r : E) (hr : h.1.1 = Sum.inl r) (ho : orient a h = false) :
    place R h = some (R.base.tail (r,a h.1)) ∧
    place R (other h) = some (R.base.head (r,a h.1)) := by
  have hb := tail_bit ho
  simp only [place,other,hr,hb,Bool.not_not]
  cases ha : a h.1 <;> exact ⟨rfl,rfl⟩

theorem ends_of_route (p : Path E k) (w : ℕ → Option V) (x i : V)
    (h0 : w 0 = some x) (hk : w k = some i)
    (ht : ∀ j : Fin k, w j.val = some (R.base.tail (p j).1) ∧
      w (j.val+1) = some (R.base.head (p j).1)) :
    Ends R i (List.ofFn p) x := by
  induction k generalizing w x with
  | zero =>
    rw [List.ofFn_zero,Ends]
    exact Option.some.inj (h0.symm.trans hk)
  | succ k ih =>
    rw [List.ofFn_succ,Ends]
    exact ⟨Option.some.inj ((ht 0).1.symm.trans h0),
      ih _ (fun t => w (t+1)) _ (ht 0).2 hk (fun j => ht j.succ)⟩

theorem certify_out [Fintype V] [Fintype E] (d : Bits m) (t : Out e a i)
    (hl : legal (At R m) K (pointing R a) (fun _ => true) P e) :
    ∃ n : ℕ, ∃ p : Path E n, ∃ u : Assignment (bond p) m,
      Certified e a d i (some t) p u := by
  let G := diagram P
  let z0 := t.val.val.val
  let z (j : ℕ) := G.step^[j] z0
  let n := minimalPeriod G.step z0
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts (G.step.injective.mem_periodicPts z0)
  have hz : z n = z0 := iterate_minimalPeriod
  have hs (j : ℕ) : z (j+1) = stitch P (other (z j)) := by
    unfold z
    rw [iterate_succ_apply']
    rfl
  have hc (j : ℕ) : internal e (z j) :=
    internal_of_piece e t.val.property (G.piece_iterate z0 j)
  have ho (j : ℕ) : orient a (z j) = false := by
    induction j with
    | zero => exact t.property
    | succ j ih =>
      have he : z (j+1) = G.step (z j) := hs j
      rw [he,orient_step e hl (hc j)]
      exact ih
  have hi : Injective (fun j : Fin n => (z j.val).1) := by
    intro j l he
    change (z j.val).1 = (z l.val).1 at he
    have hb : (z j.val).2 = (z l.val).2 := by rw [tail_bit (ho _),tail_bit (ho _),he]
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod (f := G.step) (x := z0)
      j.isLt l.isLt).mp (Prod.ext he hb))
  choose r hr using fun j : Fin n => edge_of_internal (hc j.val)
  let p : Path E n := fun j =>
    ((r j,a (z j.val).1),decide (d (z j.val).1 = a (z j.val).1))
  obtain ⟨u,hu⟩ := exists_assign (fun j : Fin n => (z j.val).1) hi
    (f := (bond p : Fin n → E ⊕ V)) hr
  have hw (j : Fin n) : anchor p u j = z j.val := by
    rw [anchor,hu]
    exact Prod.ext rfl (tail_bit (ho _)).symm
  have he (j : Fin n) : z (j.val+1) = z (next j).val := by
    unfold next
    split
    · rfl
    · rw [show j.val + 1 = n by omega]
      exact hz

  refine ⟨n,p,u,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ends_of_route p (fun j => place R (z j)) i i t.val.val.property ?_ ?_
    · rw [hz]
      exact t.val.val.property
    · intro j
      have hv := endpoints (R := R) (z j.val) (r j) (hr j) (ho _)
      exact ⟨hv.1,by rw [hs,same_place]; exact hv.2⟩
  · simp [hn.ne']
  · intro t' ht
    obtain rfl := Option.some.inj ht
    exact ⟨⟨0,hn⟩,rfl,hw _⟩
  · intro j
    rw [hu]
    rfl
  · intro j
    simp only [hu,secondary,p]
    cases h1 : a (z j.val).1 <;> cases h2 : d (z j.val).1 <;> decide
  · intro j
    rw [hw,hw]
    exact (hs j.val).symm.trans (he j)
  · intro j
    rw [hw]
    exact hc _

theorem certify [Fintype V] [Fintype E] (d : Bits m) (t : Option (Out e a i))
    (hl : legal (At R m) K (pointing R a) (fun _ => true) P e) :
    ∃ n : ℕ, ∃ p : Path E n, ∃ u : Assignment (bond p) m,
      Certified e a d i t p u := by
  cases t with
  | some t => exact certify_out d t hl
  | none =>
    let p : Path E 0 := Fin.elim0
    let u : Assignment (bond p) m := fun _ =>
      ⟨fun j => Fin.elim0 j.val,fun j => Fin.elim0 j.val⟩
    refine ⟨0,p,u,?_,by simp,by simp,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
      fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    rw [List.ofFn_zero,Ends]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end
