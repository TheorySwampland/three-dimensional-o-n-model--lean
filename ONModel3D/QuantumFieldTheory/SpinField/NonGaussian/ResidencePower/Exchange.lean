module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Determinant
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Result
import Mathlib.Tactic.Abel

/-! The six-point exchange of `large-charge/pointmirror.md` (7), with
a finite ordinary sink. The labels are kept even when sites coincide.
The determinant lower bound suffices for the main term of
`xy-threshold/dormant/residence.md` (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (evaluation freeState)
open Bridge Bridge.Arm Dipole
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

/-- Exchange one of the two positive labels at `y`. -/
theorem six_point (hν : IsFreeBoundaryState betaChi ν) (o b x y : Site) :
    Charge.kernel ν (y-x) * fourPoint ν y o x b ≤
      twoPoint ν (y-x) * mixed ν y x o b +
        fourPoint ν y o x x * fourPoint ν y y x b := by
  let p := (evaluation y / evaluation x) ^ 2
  let r := evaluation y * evaluation o / (evaluation x * evaluation b)
  have h := corr_leg hν p r y [b] [x,o] (by
    simp only [p, r, labels_cons, labels_nil, mul_one]
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel)
  have h₁ : p * evaluation x / evaluation y = evaluation y / evaluation x := by
    unfold p
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel
  have h₂ : r * evaluation y / evaluation x =
      evaluation y ^ 2 / evaluation x ^ 2 * (evaluation o / evaluation b) := by
    unfold r
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel
  have h₃ : p * evaluation o / evaluation y =
      evaluation y * evaluation o / (evaluation x * evaluation x) := by
    unfold p
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel
  have h₄ : r * evaluation y / evaluation o =
      evaluation y * evaluation y / (evaluation x * evaluation b) := by
    unfold r
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel
  simp only [legSum_cons, legSum_nil, add_zero, h₁, h₂, h₃, h₄, corr_dipole hν] at h
  rw [← Charge.integral_kernel hν]
  exact h

/-- For the ordinary four-point factor one only loses `G(y-x)`
after division by the sink two-point function. -/
theorem six_point_lower (hν : IsFreeBoundaryState betaChi ν) (b x y : Site) :
    Charge.kernel ν (y-x) *
      (twoPoint ν x * twoPoint ν (b-y) - twoPoint ν b * twoPoint ν (y-x)) ≤
      twoPoint ν (y-x) * mixed ν y x 0 b +
        fourPoint ν y 0 x x * fourPoint ν y y x b := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Charge.kernel_nonneg hν _))
    (six_point hν 0 b x y)
  rw [fourPoint_comm_left, fourPoint_comm_right, free_unique hν free_at_chi]
  have h := fourPoint_determinant betaChi_pos.le 0 y b x
  rw [sub_zero, sub_zero, ← neg_sub y x,
    spinTwoPoint_neg (Threshold.state_of_free free_at_chi).stationary] at h
  exact (le_abs_self _).trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
