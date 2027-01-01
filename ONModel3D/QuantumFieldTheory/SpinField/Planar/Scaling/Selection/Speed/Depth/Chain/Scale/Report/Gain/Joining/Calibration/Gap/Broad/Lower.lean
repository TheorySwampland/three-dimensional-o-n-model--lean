module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Layout
import Mathlib.Tactic.Linarith

/-! Undo each enlarged colour insertion against a common exterior
test. The input at a distinguished or unmarked slot can be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Release
open Symmetry.Cube (probe Cover)
open Network Network.Flow Finset Function
open Slot (Mass Room pairing)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full (Open)
open Initial.Window (shrink)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {n : ℕ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables)

local notation "W" => Mass F u
local notation "x₀" => F.slice o η.width

variable {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (L : Placement.Layout F u u n) (d : Fin n → ℕ) (X Y : Fin n → Mass F u)

include hO hi in
set_option maxHeartbeats 600000 in
theorem release_one (hu : 0 ≤ u) (S : Finset (Fin n)) (i : Fin n) (hi' : i ∉ S)
    (hr : (d i = 0 ∧ X i = Y i) ∨ (Open L i ∧ Same h o (d i) (X i) (Y i))) :
    Symmetry.Cube.read h o (Release.lower L d hu S) O (Release.swap S X Y) =
    Symmetry.Cube.read h o (Release.lower L d hu (insert i S)) O (Release.swap (insert i S) X Y) := by
  have ht : Release.swap (insert i S) X Y = update (Release.swap S X Y) i (Y i) := by
    funext j
    by_cases he : j = i <;> simp [Release.swap,he]
  have he : update (Release.swap S X Y) i (X i) = Release.swap S X Y := by
    have hx : Release.swap S X Y i = X i := ite_eq_right hi'
    exact (congrArg (update (Release.swap S X Y) i) hx.symm).trans (update_eq_self _ _)
  have ha := Release.align L d hu S hi'
  rw [ht]
  rcases hr with ⟨hz,hx⟩|⟨ho,hx⟩
  · have hh : Release.lower L d hu (insert i S) = Release.lower L d hu S := by
      refine Release.same_layout _ _ ha.center (funext fun j => ?_)
      by_cases hij : j = i
      · subst j
        apply Subtype.ext
        rw [ha.scale_eq,spacing_mul,hz,Slot.scale_val,pow_zero,inv_one,mul_one]
      exact ha.other _ hij
    rw [hh,← hx,he]
  have hc : Open (Release.lower L d hu S) i := by
    refine ⟨?_,(Release.opened L d hu S hi' ⟨ho.inside.le,ho.apart⟩).apart⟩
    have hs : (Release.lower L d hu S).scale i = L.scale i := ite_eq_right hi'
    rw [hs]
    exact ho.inside
  refine Eq.trans (congrArg (Symmetry.Cube.read h o (Release.lower L d hu S) O) he.symm) ?_
  exact Symmetry.Cube.replace h o ⟨ha.center,ha.other,ha.scale_eq⟩ hi hc (Release.swap S X Y) hx O hO

include hO hi in
theorem release_all (hu : 0 ≤ u) (hr : ∀ i, (d i = 0 ∧ X i = Y i) ∨
    (Open L i ∧ Same h o (d i) (X i) (Y i))) :
    Symmetry.Cube.read h o L O X = Symmetry.Cube.read h o (Release.lower L d hu univ) O Y := by
  have he (S : Finset (Fin n)) : Symmetry.Cube.read h o L O X =
      Symmetry.Cube.read h o (Release.lower L d hu S) O (Release.swap S X Y) := by
    induction S using Finset.induction_on with
    | empty => rw [Release.empty,show Release.swap ∅ X Y = X by funext i; simp [Release.swap]]
    | @insert i S hj ih => exact ih.trans (release_one h o hO hi L d X Y hu S i hj (hr i))
  simpa only [show Release.swap univ X Y = Y by funext i; simp [Release.swap]] using he univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
