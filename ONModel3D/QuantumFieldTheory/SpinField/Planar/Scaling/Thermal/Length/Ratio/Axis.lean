module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! Second-harmonic estimates in a moving free state. The comparison
by folding finite boxes needs no divergence of the susceptibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio

open StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian.Charge (kernel HasMirrorOrder harmonic_mirrorOrder)
open NonGaussian.Qualification (amplitude)

variable {β : ℝ}

theorem kernel_order (hb : 0 ≤ β) : HasMirrorOrder (kernel (XY.freeState β)) :=
  harmonic_mirrorOrder hb (XY.freeState_free hb) (.inr rfl)

theorem kernel_lower (hb : 0 ≤ β) (x : Site) :
    (spinTwoPoint (XY.freeState β) x ^ 2) ^ 2 ≤ kernel (XY.freeState β) x := by
  have hl := NonGaussian.Bridge.Arm.visitMoment_lower hb x 0
  rw [zero_sub,spinTwoPoint_neg (XY.freeState_stationary hb),
    spinTwoPoint_zero,mul_one] at hl
  simpa only [NonGaussian.Bridge.Arm.visitMoment,kernel,sq,div_mul_div_comm] using hl

theorem kernel_pos (hb : 0 < β) (x : Site) : 0 < kernel (XY.freeState β) x :=
  (sq_pos_of_pos (sq_pos_of_pos (NonGaussian.Bridge.Arm.spinTwoPoint_pos hb x))).trans_le
    (kernel_lower hb.le x)

theorem square_le_amplitude (hb : 0 ≤ β) (r : ℕ) :
    axial (XY.freeState β) r ^ 2 ≤ amplitude (XY.freeState β) r :=
  Real.le_sqrt_of_sq_le (kernel_lower hb _)

theorem amplitude_pos (hb : 0 < β) (r : ℕ) : 0 < amplitude (XY.freeState β) r :=
  (sq_pos_of_pos (free_axial_pos hb _)).trans_le (square_le_amplitude hb.le _)

theorem amplitude_antitone (hb : 0 ≤ β) :
    Antitone (amplitude (XY.freeState β)) :=
  fun _ _ hij => Real.sqrt_le_sqrt ((kernel_order hb).antitone hij)

theorem amplitude_le_one (hb : 0 ≤ β) (r : ℕ) :
    amplitude (XY.freeState β) r ≤ 1 := by
  simpa only [amplitude,NonGaussian.Charge.axial,Nat.cast_zero,Pi.single_zero,
    NonGaussian.Charge.kernel_zero,Real.sqrt_one] using amplitude_antitone hb (Nat.zero_le r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio
