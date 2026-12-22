module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Axis

/-! The basic estimates for the charge amplitude are consequences of
the ordinary two-leg lower bound and reflection of the second harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory StatisticalMechanics
open Threshold (betaChi_pos free_at_chi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Axial square root of the second harmonic. -/
def amplitude (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) : ℝ :=
  Real.sqrt (Charge.axial ν r)

theorem kernel_pos (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    0 < Charge.kernel ν x := by
  rw [free_unique hν free_at_chi]
  have hl := Bridge.Arm.visitMoment_lower betaChi_pos.le x 0
  have hp := Bridge.Arm.spinTwoPoint_pos betaChi_pos
  have h := pos_of_mul_pos_left
    ((mul_pos (pow_pos (hp x) 2) (pow_pos (hp (0-x)) 2)).trans_le hl) (hp 0).le
  simpa only [Bridge.Arm.visitMoment, Charge.kernel, sq, div_mul_div_comm] using h

theorem amplitude_pos (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    0 < amplitude ν r :=
  Real.sqrt_pos.mpr (kernel_pos hν _)

theorem amplitude_antitone (hν : IsFreeBoundaryState betaChi ν) :
    Antitone (amplitude ν) :=
  fun _ _ h => Real.sqrt_le_sqrt (Charge.axial_antitone hν h)

theorem amplitude_logConvex (hν : IsFreeBoundaryState betaChi ν) (m n : ℕ) :
    amplitude ν (m+n)^2 ≤ amplitude ν m * amplitude ν (m+2*n) := by
  have h := Real.sqrt_le_sqrt (Charge.axial_logConvex hν m n)
  rw [Real.sqrt_sq (Charge.axial_nonneg hν _), Real.sqrt_mul (Charge.axial_nonneg hν _)] at h
  rwa [amplitude, Real.sq_sqrt (Charge.axial_nonneg hν _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
end
