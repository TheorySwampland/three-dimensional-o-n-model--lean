module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
public import ONModel3D.StatisticalMechanics.Susceptibility.Mask.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Planar
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Result

/-! The susceptibility, axial test and magnetic density are evaluated
in the same infinite-volume free state. Both normalizations of the box
sum include the spin at the origin and use the full dot product. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open MeasureTheory NonGaussian Threshold
open StatisticalMechanics (free_unique)
open StatisticalMechanics.Susceptibility hiding boxSum

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem moment_eq (hν : IsFreeBoundaryState betaChi ν) : Moment.X = boxSum ν := by
  rw [free_unique hν free_at_chi]
  rfl

theorem correlation_eq (hν : IsFreeBoundaryState betaChi ν) : Mask.G = twoPoint ν := by
  rw [free_unique hν free_at_chi]

theorem density_eq (hν : IsFreeBoundaryState betaChi ν) : Mask.density = boxDensity ν := by
  funext r
  rw [Mask.density, moment_eq hν]
  rfl

theorem amplitude_eq (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    Mask.amplitude r = boxSum ν r / (r : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Mask.amplitude, moment_eq hν]

theorem lower (hν : IsFreeBoundaryState betaChi ν) {p : ℝ} (hp : 1 < p) (hp' : p < 3/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → c * (R : ℝ)^p ≤ boxSum ν R := by
  rw [← moment_eq hν]
  exact Moment.lower p hp hp'

/-- At the upper end the strict power is known from unit radius. -/
theorem upper (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < C ∧
      ∀ R : ℕ, 1 ≤ R → boxSum ν R ≤ C * (R : ℝ)^(2 - ε) := by
  obtain ⟨ε,hε,C,hC,_,h⟩ := StatisticalMechanics.PhaseDiagram.Decay.Planar.boundary_power hν
  refine ⟨min ε (1/4),C,lt_min hε (by norm_num),min_le_right ..,hC,fun R hR => ?_⟩
  refine (h R hR).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hR)
    (sub_le_sub_left (min_le_left ..) 2)

theorem quadratic (hν : IsFreeBoundaryState betaChi ν) {r R : ℕ} (hr : 1 ≤ r) (hrR : r ≤ R) :
    boxSum ν R / boxSum ν r ≤ Critical.slidingConstant * ((R : ℝ) / r)^2 := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (boxSum_pos hν _) (by positivity)]
  have h := boxSum_scale hν hr hrR
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
