module

public import ONModel3D.StatisticalMechanics.Susceptibility.Plate.Local

/-! A single nonnegative weight controls all six shallow layers, with
logarithmic cost against the two prescribed endpoint correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate

open Finset Filter
open QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Prediction (Side)
open NonGaussian.Threshold.Window (pointFactor)
open Planar.Scaling.Endpoint (layer)
open Planar.IntegerCharge.Growth.Stop (sink)

theorem exists_weight : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∃ p : Site → ℝ, 0 ≤ p ∧
    (∑ x ∈ box (2*R), p x * (Mask.G x + Mask.G (x - sink R))) ≤
      C * Mask.density R * (1 + Real.log R) ∧
    ∀ e : Side, ∀ x ∈ box R,
      let d := layer R e x + 1
      80*d < R → Moment.X d / ((R:ℝ)^4 * (d:ℝ)^2) ≤ C * Mask.weight R p x := by
  let C := max (600 * pointFactor) 9
  have hc : 9 ≤ C := le_max_right _ _
  refine ⟨C, lt_of_lt_of_le (by norm_num) hc, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hr : 0 < R := hR
  refine ⟨profile R, profile_nonneg R, (cost hr).trans ?_, ?_⟩
  · have hl : 0 ≤ Real.log (R:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hR)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (density_nonneg R))
      (add_nonneg zero_le_one hl)
  · intro e x hx d hd
    exact (shallow e hx hd).trans (mul_le_mul_of_nonneg_right hc (weight_nonneg R x))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate
end
