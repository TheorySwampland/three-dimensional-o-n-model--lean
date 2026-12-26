module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Axis

/-! The dyadic excess is the negative base-two logarithm of the
charge-two amplitude in magnetic box units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log

open NonGaussian Scaling.Collision
open Threshold (boxSum_pos)
open Qualification (amplitude_pos)

variable {ν : State}

theorem relative_pos (hν : IsFreeBoundaryState betaChi ν) {R : ℕ} (hR : 1 ≤ R) :
    0 < relativeAmplitude ν R := by
  rw [relativeAmplitude, Growth.secondAmplitude_eq]
  exact div_pos (amplitude_pos hν R)
    (div_pos (boxSum_pos hν R) (pow_pos (Nat.cast_pos.mpr hR) 3))

theorem log_relative (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    Real.logb 2 (relativeAmplitude ν (2^j)) = -excess ν j := by
  have hx := boxSum_pos hν (2^j)
  rw [relativeAmplitude, Growth.secondAmplitude_eq, Nat.cast_pow, Nat.cast_two,
    Real.logb_div (amplitude_pos hν _).ne' (by positivity),
    Real.logb_div hx.ne' (by positivity), Real.logb_pow 2 ((2 : ℝ)^j) 3,
    Budget.logb_two_pow, Nat.cast_ofNat, excess, neg_sub]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log
