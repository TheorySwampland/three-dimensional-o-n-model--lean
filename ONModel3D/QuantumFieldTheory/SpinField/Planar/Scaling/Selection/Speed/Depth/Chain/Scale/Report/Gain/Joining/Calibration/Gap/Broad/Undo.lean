module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Shrink

import Mathlib.Tactic.Linarith

/-! Undo each enlarged colour insertion against a common exterior
test. The input at a distinguished or unmarked slot can be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout

open Release (Same swap)
open Symmetry.Cube (probe Cover)
open Network Network.Flow Finset Function
open Slot (Mass Room pairing)
open Letter.Period.Magnetic
open Initial.Window (shrink)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {n : ℕ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables)

local notation "W" => Mass F u
local notation "x₀" => F.slice o η.width

variable {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (L : Layout F u n) (d : Fin n → ℕ) (X Y : Fin n → Mass F u)

theorem ext_layout (H : Layout F u n)
    (hr : L.room = H.room) (hc : L.center = H.center) (hs : L.scale = H.scale) : L = H := by
  cases L
  cases H
  cases hr
  cases hc
  cases hs
  rfl

include hO hi in
set_option maxHeartbeats 600000 in
theorem release_one (hu : ∀ i, 0 ≤ L.room i) (S : Finset (Fin n)) (i : Fin n) (hi' : i ∉ S)
    (hr : (d i = 0 ∧ X i = Y i) ∨ (Open L i ∧ Same h o (d i) (X i) (Y i))) :
    read h o (lower L d hu S) O (Release.swap S X Y) =
    read h o (lower L d hu (insert i S)) O (Release.swap (insert i S) X Y) := by
  have ht : Release.swap (insert i S) X Y = update (Release.swap S X Y) i (Y i) := by
    funext j
    by_cases he : j = i <;> simp [Release.swap,he]
  have he : update (Release.swap S X Y) i (X i) = Release.swap S X Y := by
    have hx : Release.swap S X Y i = X i := ite_eq_right hi'
    exact (congrArg (update (Release.swap S X Y) i) hx.symm).trans (update_eq_self _ _)
  have ha := align L d hu S hi'
  rw [ht]
  rcases hr with ⟨hz,hx⟩|⟨ho,hx⟩
  · have hh : lower L d hu (insert i S) = lower L d hu S := by
      refine ext_layout _ _ ha.room ha.center (funext fun j => ?_)
      by_cases hij : j = i
      · subst j
        apply Subtype.ext
        rw [ha.scale_eq,spacing_mul,hz,Slot.scale_val,pow_zero,inv_one,mul_one]
      exact ha.other _ hij
    rw [hh,← hx,he]
  have hc := opened L d hu S hi' ho
  refine Eq.trans (congrArg (read h o (lower L d hu S) O) he.symm) ?_
  exact replace h o ha O hi hc (Release.swap S X Y) hx hO

include hO hi in
theorem release_all (hu : ∀ i, 0 ≤ L.room i) (hr : ∀ i, (d i = 0 ∧ X i = Y i) ∨
    (Open L i ∧ Same h o (d i) (X i) (Y i))) :
    read h o L O X = read h o (lower L d hu univ) O Y := by
  have he (S : Finset (Fin n)) : read h o L O X =
      read h o (lower L d hu S) O (Release.swap S X Y) := by
    induction S using Finset.induction_on with
    | empty => rw [empty,show Release.swap ∅ X Y = X by funext i; simp [Release.swap]]
    | @insert i S hj ih => exact ih.trans (release_one h o hO hi L d X Y hu S i hj (hr i))
  simpa only [show Release.swap univ X Y = Y by funext i; simp [Release.swap]] using he univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout
end
