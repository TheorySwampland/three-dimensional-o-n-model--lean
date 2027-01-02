module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Expense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the cost of a middle graph from the fixed global sphere to its own local scale. The remaining common factor grows at most exponentially in the number of local volume units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Lens (light)
open Real (exp)

variable {κ : Type} {F : Frame κ} {M m : Model F} {s ζ : ℝ}

def excess (F : Frame κ) (ζ s : ℝ) :=
  exp (ζ * gapRate F.ratio.val * (Atlas.area.real Set.univ * (s^3)⁻¹))

theorem middle (hζ : 0 < ζ) (hs : 0 < s) (hr : s ≤ 1/8)
    (hc : m.cost ≤ M.cost) (ha : m.mark ≤ M.mark) (hl : m.loss ≤ ζ) (J : Graph) :
    m.price (1/8) J ≤ excess F ζ s * (light M ζ hζ).price s J := by
  have hg : 0 ≤ J.gap (1/8) := Atlas.Gap.nonneg ..
  have hq := gapRate_pos F.ratio.val
  have hp : 0 ≤ Model.extent F J (1/8) := by unfold Model.extent; positivity
  have hu := mul_le_mul_of_nonneg_left (increase J hs hr) (mul_pos hζ hq).le
  have he : m.loss * Model.extent F J (1/8) ≤
      ζ * gapRate F.ratio.val * (Atlas.area.real Set.univ * (s^3)⁻¹) +
        ζ * Model.extent F J s := by
    refine (mul_le_mul_of_nonneg_right hl hp).trans ?_
    unfold Model.extent
    linarith only [hu]
  change m.price (1/8) J ≤ excess F ζ s * (M.cost^J.word.1 * M.mark^count J.word.2 *
    exp (ζ * Model.extent F J s))
  rw [Model.price,mul_left_comm (excess F ζ s),excess,← Real.exp_add]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ m.cost_pos.le hc _)
    (pow_le_pow_left₀ m.mark_pos.le ha _) (pow_pos m.mark_pos _).le (pow_pos M.cost_pos _).le)
      (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
        (mul_nonneg (pow_pos M.cost_pos _).le (pow_pos M.mark_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
