module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! In coordinates on the upper unit hyperboloid the inverse diamond
motion shifts one time coordinate. Its scalar factor is precisely the
ratio of the two chart scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open QFTInfra.Foundation
open UniqueCFT.Diamond (time minkowski)
open Real (sinh cosh)

def diamondScale (t : ℝ) (v : Point 2) : ℝ := (cosh t + v 0)⁻¹

def diamondPoint (t : ℝ) (v : Point 2) : Point 2 :=
  diamondScale t v • ![sinh t, v 1, v 2]

variable {v : Point 2}

theorem diamondScale_pos (hv : 0 < v 0) (t : ℝ) : 0 < diamondScale t v :=
  inv_pos.mpr (add_pos (Real.cosh_pos t) hv)

theorem diamondPoint_time (t : ℝ) (v : Point 2) :
    diamondPoint t v 0 = sinh t / (cosh t + v 0) :=
  (div_eq_inv_mul _ _).symm

theorem diamondPoint_square (hv : 0 < v 0) (hv' : minkowski v v = 1) (t : ℝ) :
    minkowski (diamondPoint t v) (diamondPoint t v) = (cosh t - v 0) / (cosh t + v 0) := by
  have hp := add_pos (Real.cosh_pos t) hv
  rw [diamondPoint, UniqueCFT.Diamond.minkowski_diag_smul, diamondScale]
  unfold minkowski at hv'
  change (cosh t + v 0)⁻¹ ^ 2 * (sinh t * sinh t - v 1 * v 1 - v 2 * v 2) = _
  field_simp
  nlinarith only [hv', Real.cosh_sq_sub_sinh_sq t]

private theorem hyperbolic (s : ℝ) :
    (1 - flowParameter s ^ 2) * cosh s = 1 + flowParameter s ^ 2 ∧
    (1 - flowParameter s ^ 2) * sinh s = -(2 * flowParameter s) := by
  have he : 2 * (s/2) = s := by ring
  have hc : cosh s = cosh (s/2)^2 + sinh (s/2)^2 := by rw [← Real.cosh_two_mul, he]
  have hs : sinh s = 2 * sinh (s/2) * cosh (s/2) := by rw [← Real.sinh_two_mul, he]
  have hp := Real.cosh_pos (s/2)
  have hq : 1 - flowParameter s ^ 2 = (cosh (s/2) ^ 2)⁻¹ := by
    rw [flowParameter, Real.tanh_eq_sinh_div_cosh, neg_sq]
    field_simp
    nlinarith only [Real.cosh_sq_sub_sinh_sq (s/2)]
  rw [hq, hc, hs, flowParameter, Real.tanh_eq_sinh_div_cosh]
  constructor <;> field_simp

theorem denom_chart (hv : 0 < v 0) (hv' : minkowski v v = 1) (s t : ℝ) :
    flowDenom s (diamondPoint t v) =
      (1 - flowParameter s ^ 2) * (cosh (t-s) + v 0) / (cosh t + v 0) := by
  have hp := add_pos (Real.cosh_pos t) hv
  rw [flowDenom, diamondPoint_time, diamondPoint_square hv hv', Real.cosh_sub]
  calc
    _ = ((1 + flowParameter s ^ 2) * cosh t - (-(2 * flowParameter s)) * sinh t +
        (1 - flowParameter s ^ 2) * v 0) / (cosh t + v 0) := by field_simp; ring
    _ = _ := by rw [← (hyperbolic s).1, ← (hyperbolic s).2]; ring

theorem factor_chart (hv : 0 < v 0) (hv' : minkowski v v = 1) (s t : ℝ) :
    flowFactor s (diamondPoint t v) = diamondScale (t-s) v / diamondScale t v := by
  have hp := add_pos (Real.cosh_pos t) hv
  have hp' := add_pos (Real.cosh_pos (t-s)) hv
  have hq : 0 < 1 - flowParameter s ^ 2 := by
    rw [flowParameter, neg_sq]
    exact sub_pos.mpr (Real.tanh_sq_lt_one _)
  rw [flowFactor, denom_chart hv hv', diamondScale, diamondScale]
  field_simp

theorem offset_chart (hv : 0 < v 0) (hv' : minkowski v v = 1) (s t : ℝ) :
    flowOffset s (diamondPoint t v) = (sinh (t-s) - sinh t) / (cosh (t-s) + v 0) := by
  have hp := add_pos (Real.cosh_pos t) hv
  have hp' := add_pos (Real.cosh_pos (t-s)) hv
  have hq : 0 < 1 - flowParameter s ^ 2 := by
    rw [flowParameter, neg_sq]
    exact sub_pos.mpr (Real.tanh_sq_lt_one _)
  have he : flowParameter s * (1 + minkowski (diamondPoint t v) (diamondPoint t v)) +
      2 * flowParameter s ^ 2 * diamondPoint t v 0 =
      (1 - flowParameter s ^ 2) * (sinh (t-s) - sinh t) / (cosh t + v 0) := by
    rw [diamondPoint_square hv hv', diamondPoint_time, Real.sinh_sub]
    calc
      _ = (((1 + flowParameter s ^ 2) - (1 - flowParameter s ^ 2)) * sinh t -
          (-(2 * flowParameter s)) * cosh t) / (cosh t + v 0) := by field_simp; ring
      _ = _ := by rw [← (hyperbolic s).1, ← (hyperbolic s).2]; ring
  rw [flowOffset, he, denom_chart hv hv']
  field_simp

/-- The negative shift is the inverse motion, as required for a pullback of tests. -/
theorem point_chart (hv : 0 < v 0) (hv' : minkowski v v = 1) (s t : ℝ) :
    flowPoint s (diamondPoint t v) = diamondPoint (t-s) v := by
  have hp := add_pos (Real.cosh_pos t) hv
  have hp' := add_pos (Real.cosh_pos (t-s)) hv
  rw [flowPoint, factor_chart hv hv', offset_chart hv hv']
  funext i
  fin_cases i <;> simp [diamondPoint, diamondScale, time] <;> field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
end
