module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The physical weight from the projected chain satisfies the
required rate of change on every child-to-parent pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Projection Atlas
variable {m n : ℕ} {τ a A : ℝ}

theorem nearby (ha : 0 < a) (ht : 0 ≤ τ) (h : τ * (A/n) ≤ a/8)
    {x : Cell m} {y : Cell n} (z : Atlas.Space) (hd : dist x.center y.center ≤ A/n) :
    dist (Projection.rate m τ a z x) (Projection.rate n τ a z y) ≤ 1/8 := by
  unfold Projection.rate
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha,
    ← mul_sub,abs_mul,abs_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left ((abs_dist_sub_le _ _ z).trans hd) ht).trans ?_
  linarith

theorem room (hs : τ*A ≤ 1/8)
    (hn : 0 < n) (hh : 1 ≤ a*n) : τ*(A/n) ≤ a/8 := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
