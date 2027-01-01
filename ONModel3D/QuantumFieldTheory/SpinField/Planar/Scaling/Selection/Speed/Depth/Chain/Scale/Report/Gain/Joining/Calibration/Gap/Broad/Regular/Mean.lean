module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Output

/-! Undo the letter and graph transformations on the output.
Averaging the resulting family costs nothing in the sum of norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

open Finset
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Precision.Activity (size residue)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (β : Group3 →* Equiv.Perm A) (R : Group3 → E →L[ℝ] E)
    (P : Children A E m → A → E) (V : Children A E m)
local notation "c" => (Fintype.card Group3:ℝ)⁻¹

theorem continuous_move (g : Group3) :
    Continuous (move (m := m) β R g) :=
  continuous_pi fun _ => (letter β R g).continuous.comp (continuous_apply _)

theorem continuous_output (h : Continuous P) : Continuous (output β R P) := by
  refine continuous_pi fun a => ?_
  unfold output
  refine continuous_const.smul (continuous_finsetSum _ fun g _ => ?_)
  exact (R g⁻¹).continuous.comp ((continuous_apply ((β g).symm a)).comp
    (h.comp (continuous_move β R g)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
end
