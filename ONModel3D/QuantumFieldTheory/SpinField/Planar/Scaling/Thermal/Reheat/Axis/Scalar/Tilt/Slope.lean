module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Plane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Ring

/-! A prescribed tilted time direction can separate the two axial
magnetic readings, with its normal known in the original coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Matrix QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress.Insertion.Radial (planeFrame plane_mulVec plane_left plane_orthogonal)

theorem tilt_slope (r : ℝ) (hr : 0 < r) (y : Point 2) (j : Fin 3) (hj : j ≠ 0)
    (a : ℝ) (ha : y 0 + a*y j < 0) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 ∧ ∃ t > (0:ℝ),
      Rotation.Positive 0 (fun i : Fin 2 => O.mulVec (![0,axisPoint r] i - y) + axisPoint (-t)) ∧
        ∃ c > (0:ℝ), ∀ k, O 0 k = c * ((if k = 0 then 1 else 0) + a * (if k = j then 1 else 0)) := by
  let O := planeFrame 0 j (Real.arctan a)
  let c := Real.cos (Real.arctan a)
  have hc : 0 < c := Real.cos_arctan_pos a
  let b := -(c * (y 0 + a*y j))
  have hb : 0 < b := neg_pos.mpr (mul_neg_of_pos_of_neg hc ha)
  have hrow (z : Point 2) : O.mulVec z 0 = c * (z 0 + a*z j) := by
    dsimp only [O,c]
    rw [plane_mulVec, plane_left hj.symm]
    rw [Real.cos_arctan, Real.sin_arctan]
    ring
  let u (i : Fin 2) := O.mulVec (![0,axisPoint r] i - y) + axisPoint (-(b/2))
  have h₀ : u 0 0 = b/2 := by
    change (O.mulVec (0-y)) 0 + axisPoint (-(b/2)) 0 = _
    simp only [hrow, zero_sub, Pi.neg_apply, axisPoint, Pi.single_eq_same]
    dsimp only [b]
    ring
  have h₁ : u 1 0 = b/2+c*r := by
    change (O.mulVec (axisPoint r-y)) 0 + axisPoint (-(b/2)) 0 = _
    simp only [hrow, Pi.sub_apply, axisPoint,
      Pi.single_eq_same, Pi.single_eq_of_ne hj, zero_sub]
    dsimp only [b]
    ring
  have hpos : 0 < u 0 0 := by rw [h₀]; exact half_pos hb
  have hgap : u 0 0 < u 1 0 := by rw [h₀,h₁]; exact lt_add_of_pos_right _ (mul_pos hc hr)
  refine ⟨O,plane_orthogonal hj.symm _,b/2,half_pos hb,?_,c,hc,?_⟩
  · change Rotation.Positive 0 u
    constructor
    · intro i
      fin_cases i
      · exact hpos
      · exact hpos.trans hgap
    · intro i k h
      fin_cases i <;> fin_cases k
      · rfl
      · exact (hgap.ne h).elim
      · exact (hgap.ne h.symm).elim
      · rfl
  · intro k
    have he := hrow (Pi.single k 1)
    rw [Matrix.mulVec_single_one] at he
    simpa [Pi.single_apply, eq_comm] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
