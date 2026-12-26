module

public import ONModel3D.StatisticalMechanics.Cylinder.Green.Half
import Mathlib.Tactic

/-! Covariances of the periodic Green function with the inverse period
placed outside the time-frequency sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green

open MeasureTheory Real
open Complex (I)

variable {s x ω : ℝ} {r R M : ℕ}

theorem cross_sum (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (hω : 0 < ω) :
    (∑' j : ℤ, Real.cos (2*π*j*((r:ℝ)/2)/M) / ((2*π*j/M)^2 + ω^2)) / M =
      (decay r ω + decay R ω) / (2*ω*(1 - decay r ω * decay R ω)) := by
  rw [← tsum_div_const]
  exact (cross hr hR hM hω).tsum_eq

theorem variance_sum (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (hω : 0 < ω) :
    (∑' j : ℤ, 1 / ((2*π*j/M)^2 + ω^2)) / M =
      (1 + decay r ω * decay R ω) / (2*ω*(1 - decay r ω * decay R ω)) := by
  rw [← tsum_div_const]
  exact (variance hr hR hM hω).tsum_eq

theorem difference_sum (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) :
    (∑' j : ℤ, (2 - 2 * Real.cos (2*π*j*((r:ℝ)/2)/M)) / (2*π*j/M)^2) / M =
      (r:ℝ)*R/(4*M) := by
  rw [← tsum_div_const]
  exact (difference hr hR hM).tsum_eq

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green
end
