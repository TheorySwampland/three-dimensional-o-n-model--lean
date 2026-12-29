module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Slope
import Mathlib.Tactic.Ring

/-! A transverse component of the displacement supplies an admissible
slope for the positive-time chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)

theorem tilt (r : ℝ) (hr : 0 < r) (y : Point 2) (hy : y 1 ≠ 0) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 ∧ ∃ t > (0:ℝ),
      Rotation.Positive 0 (fun i : Fin 2 => O.mulVec (![0,axisPoint r] i - y) + axisPoint (-t)) := by
  let a := (-1-y 0) / y 1
  have ha : y 0 + a*y 1 = -1 := by
    dsimp only [a]
    rw [div_mul_cancel₀ _ hy]
    ring
  obtain ⟨O,hO,t,ht,hp,_⟩ := tilt_slope r hr y 1 (by decide) a (by rw [ha]; exact neg_lt_zero.mpr one_pos)
  exact ⟨O,hO,t,ht,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
