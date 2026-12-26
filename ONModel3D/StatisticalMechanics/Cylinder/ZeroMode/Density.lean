module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Turn
public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Normalization
import Mathlib.Tactic

/-! The zero-mode densities depend on the Euclidean square of the transverse coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

open Real ProbabilityTheory

theorem pdf_centered {s : ℝ} (hs : 0 < s) (z : Field N) :
    Mehler.pdf s 0 z = (2 * π * s)⁻¹ ^ Shape.d N *
      Real.exp (-(∑ i, z i ^ 2) / (2 * s)) := by
  simp only [Mehler.pdf, gaussianPDFReal_def, Real.coe_toNNReal _ hs.le, Pi.zero_apply,
    sub_zero, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Chart.card_axis,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, inv_pow]
  rw [Shape.sqrt_pow N (by positivity), Real.inv_rpow (by positivity)]

theorem amplitude_sq (hρ : 0 < ρ) (hr : 0 < r) (z : Field N) :
    amplitude ρ r z ^ 2 =
      (2 * ρ / (π * r)) ^ Shape.d N * Real.exp (-(2 * ρ) * (∑ i, z i ^ 2) / r) := by
  rw [square hρ hr, pdf_centered (variance_pos hρ hr), variance]
  congr 2 <;> field_simp <;> norm_num

theorem joint_pdf (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (z : Field N) :
    Mehler.pdf (joint ρ r R) 0 z =
      (ρ * (r + (R:ℝ)) / (π * r * R)) ^ Shape.d N *
      Real.exp (-(ρ * (r + (R:ℝ))) * (∑ i, z i ^ 2) / (r * (R:ℝ))) := by
  rw [pdf_centered (joint_pos hρ hr hR), joint]
  congr 2 <;> field_simp

theorem amplitude_rotate (ρ : ℝ) (r : ℕ) (g : H N) (z : Field N) :
    amplitude ρ r (rotate g z) = amplitude ρ r z := by
  by_cases h : 0 < variance ρ r
  · simp only [amplitude, pdf_centered h, rotate_sq]
  simp only [amplitude, Mehler.pdf, Real.toNNReal_of_nonpos (le_of_not_gt h),
    gaussianPDFReal_zero_var, Pi.zero_apply]

theorem amplitude_turn (ρ : ℝ) (r : ℕ) (g : H N) (x z : Field N) :
    amplitude ρ r (turn g x z) = amplitude ρ r (z - x) :=
  amplitude_rotate ρ r g _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
