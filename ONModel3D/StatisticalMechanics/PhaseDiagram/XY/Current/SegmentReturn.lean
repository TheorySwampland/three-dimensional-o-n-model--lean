module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Positive first returns to the unpaired half-edges in a finite diagram.
The reversal of an edge has no fixed points. The vertex pairing fixes
exactly the unpaired half-edges, so those are the only places a walk can
turn back. Its first return exchanges the two ends of a segment.

For the finite permutation argument see Robert D. Barish, PlanarFlow,
`Plane/Orbit.lean`, a1e6317d379477a08425be578ab9c0f855143afb (Apache-2.0).
For the alternating-walk midpoint argument see the same author's Kasteleyn,
`Plane/Matching.lean`, 85d71d0499d47f3da2af9e754deeb39003bbf13f (Apache-2.0).
Here the return is defined on a subtype and one involution can have fixed points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Function
open scoped Classical

variable {H : Type}

namespace First

variable [Finite H] (f : Equiv.Perm H) {p : H → Prop}

theorem exists_hit (x : Subtype p) : ∃ n : ℕ, 0 < n ∧ p (f^[n] x.val) := by
  refine ⟨minimalPeriod f x.val,minimalPeriod_pos_of_mem_periodicPts
    (f.injective.mem_periodicPts x.val),?_⟩
  rw [iterate_minimalPeriod]
  exact x.property

def time (x : Subtype p) : ℕ := Nat.find (exists_hit f x)

theorem time_pos (x : Subtype p) : 0 < time f x := (Nat.find_spec (exists_hit f x)).1

def hit (x : Subtype p) : Subtype p :=
  ⟨f^[time f x] x.val,(Nat.find_spec (exists_hit f x)).2⟩

theorem skip (x : Subtype p) {i : ℕ} (hi : 0 < i) (hlt : i < time f x) :
    ¬p (f^[i] x.val) :=
  fun h => Nat.find_min (exists_hit f x) hlt ⟨hi,h⟩

theorem time_eq (x : Subtype p) {n : ℕ} (hn : 0 < n) (hend : p (f^[n] x.val))
    (hskip : ∀ i, 0 < i → i < n → ¬p (f^[i] x.val)) : time f x = n :=
  (Nat.find_eq_iff (exists_hit f x)).mpr ⟨⟨hn,hend⟩,fun i hi h => hskip i h.1 hi h.2⟩

end First

/-- Two permutations on the same labelled half-edges. The fixed points
of the pairing are the ends exposed by removing local pairings. -/
structure Diagram (H : Type) where
  rev : Equiv.Perm H
  pair : Equiv.Perm H
  rev_invol : Involutive rev
  pair_invol : Involutive pair
  rev_ne : ∀ h, rev h ≠ h

namespace Diagram

variable (G : Diagram H)

abbrev Tip := {h : H // G.pair h = h}

def step : Equiv.Perm H := G.rev.trans G.pair

theorem step_apply (h : H) : G.step h = G.pair (G.rev h) := rfl

theorem retrace (h : H) (n : ℕ) :
    G.step^[n] (G.pair (G.step^[n] h)) = G.pair h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply,ih,G.step_apply,G.step_apply,
      G.pair_invol,G.rev_invol]

theorem retrace_prefix (h : H) {i n : ℕ} (hi : i ≤ n) :
    G.step^[i] (G.pair (G.step^[n] h)) = G.pair (G.step^[n-i] h) := by
  have he : G.step^[n] h = G.step^[i] (G.step^[n-i] h) := by
    rw [← iterate_add_apply,Nat.add_sub_cancel' hi]
  rw [he,G.retrace]

variable [Finite H]

def length (x : G.Tip) : ℕ := First.time G.step x

def mate (x : G.Tip) : G.Tip := First.hit G.step x

theorem length_pos (x : G.Tip) : 0 < G.length x := First.time_pos G.step x

theorem mate_val (x : G.Tip) : (G.mate x).val = G.step^[G.length x] x.val := rfl

theorem interior (x : G.Tip) {i : ℕ} (hi : 0 < i) (hlt : i < G.length x) :
    G.pair (G.step^[i] x.val) ≠ G.step^[i] x.val :=
  First.skip G.step x hi hlt

theorem reverse_path (x : G.Tip) (i : ℕ) (hi : i ≤ G.length x) :
    G.step^[i] (G.mate x).val = G.pair (G.step^[G.length x - i] x.val) := by
  rw [← (G.mate x).property,G.mate_val,G.retrace_prefix _ hi]

theorem mate_back (x : G.Tip) : G.step^[G.length x] (G.mate x).val = x.val := by
  rw [G.reverse_path x _ le_rfl,Nat.sub_self,iterate_zero_apply,x.property]

theorem length_mate (x : G.Tip) : G.length (G.mate x) = G.length x := by
  refine First.time_eq G.step (G.mate x) (G.length_pos x) ?_ ?_
  · rw [G.mate_back,x.property]
  · intro i hi hlt
    change G.pair (G.step^[i] (G.mate x).val) ≠ _
    rw [G.reverse_path x i hlt.le]
    exact fun h => G.interior x (i := G.length x - i) (by omega) (by omega) (G.pair.injective h)

theorem mate_invol : Involutive G.mate := by
  intro x
  apply Subtype.ext
  rw [G.mate_val,G.length_mate,G.mate_back]

/-- An even return to the starting tip would expose an earlier tip.
An odd return to it would fix a half-edge under edge reversal. -/
theorem mate_ne (x : G.Tip) : G.mate x ≠ x := by
  intro h
  have hp := G.length_pos x
  have hr (i : ℕ) (hi : i ≤ G.length x) :
      G.step^[i] x.val = G.pair (G.step^[G.length x - i] x.val) := by
    simpa only [h] using G.reverse_path x i hi
  by_cases he : G.length x % 2 = 0
  · have hm := hr (G.length x / 2) (by omega)
    rw [show G.length x - G.length x / 2 = G.length x / 2 by omega] at hm
    exact G.interior x (i := G.length x / 2) (by omega) (by omega) hm.symm
  · have hm := hr (G.length x / 2 + 1) (by omega)
    rw [show G.length x - (G.length x / 2 + 1) = G.length x / 2 by omega,
      iterate_succ_apply',G.step_apply] at hm
    exact G.rev_ne _ (G.pair.injective hm)

end Diagram
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end
