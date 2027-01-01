module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Layout
import Mathlib.Tactic.Linarith

/-! Undo each enlarged colour insertion against a common exterior
test. The input at a distinguished or unmarked slot can be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release

open Network Network.Flow Finset Function
open Slot (Mass Room pairing)
open Letter.Period.Magnetic
open Initial.Place (Open reading)
open Initial.Window (shrink)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {n : ℕ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables)

local notation "W" => Mass F u
local notation "x₀" => F.slice o η.width

def Same (k : ℕ) (x y : W) : Prop :=
  ∀ O : Family, Mark.Book.Remote F O →
    pairing h.fit.one h.upper η O o x₀ (shrink h k y) = pairing h.fit.one h.upper η O o x₀ x

def swap (S : Finset (Fin n)) (X Y : Fin n → W) (i : Fin n) :=
  if i ∈ S then Y i else X i

variable (m : ℕ) {O : Family} (hO : Mark.Book.Remote F O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (L : Placement.Layout F u u n) (d : Fin n → ℕ) (X Y : Fin n → Mass F u)

theorem same_layout (H : Placement.Layout F u u n)
    (hc : L.center = H.center) (hs : L.scale = H.scale) : L = H := by
  cases L
  cases H
  cases hc
  cases hs
  rfl

include hO hi in
set_option maxHeartbeats 600000 in
theorem next (hu : 0 ≤ u) (S : Finset (Fin n)) (i : Fin n) (hi' : i ∉ S)
    (hr : (d i = 0 ∧ X i = Y i) ∨ (Open L i ∧ Same h o (d i) (X i) (Y i))) :
    reading h o m O (lower L d hu S) (swap S X Y) =
    reading h o m O (lower L d hu (insert i S)) (swap (insert i S) X Y) := by
  have ht : swap (insert i S) X Y = update (swap S X Y) i (Y i) := by
    funext j
    by_cases he : j = i <;> simp [swap,he]
  have he : update (swap S X Y) i (X i) = swap S X Y := by
    have hx : swap S X Y i = X i := ite_eq_right hi'
    exact (congrArg (update (swap S X Y) i) hx.symm).trans (update_eq_self _ _)
  have ha := align L d hu S hi'
  rw [ht]
  rcases hr with ⟨hz,hx⟩|⟨ho,hx⟩
  · have hh : lower L d hu (insert i S) = lower L d hu S := by
      refine same_layout _ _ ha.center (funext fun j => ?_)
      by_cases hij : j = i
      · subst j
        apply Subtype.ext
        rw [ha.scale_eq,spacing_mul,hz,Slot.scale_val,pow_zero,inv_one,mul_one]
      exact ha.other _ hij
    rw [hh,← hx,he]
  have hc := opened L d hu S hi' ho
  refine Eq.trans (congrArg (reading h o m O (lower L d hu S)) he.symm) ?_
  refine Initial.Place.mixed η i (X i) (Y i) (Initial.Place.separate h o m O (lower L d hu S))
    (Initial.Place.separate h o m O (lower L d hu (insert i S))) (fun z => ?_) (swap S X Y)
  rw [Initial.Place.larger h o m hO hi hc z,Initial.Place.smaller h o m hO hi hc z ha]
  exact (hx _ (Initial.Place.socket_remote hc h z m hO)).symm

include hO hi in
theorem all (hu : 0 ≤ u) (hr : ∀ i, (d i = 0 ∧ X i = Y i) ∨
    (Open L i ∧ Same h o (d i) (X i) (Y i))) :
    reading h o m O L X = reading h o m O (lower L d hu univ) Y := by
  have he (S : Finset (Fin n)) : reading h o m O L X =
      reading h o m O (lower L d hu S) (swap S X Y) := by
    induction S using Finset.induction_on with
    | empty => rw [empty,show swap ∅ X Y = X by funext i; simp [swap]]
    | @insert i S hj ih => exact ih.trans (next h o m hO hi L d X Y hu S i hj (hr i))
  simpa only [show swap univ X Y = Y by funext i; simp [swap]] using he univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release
end
