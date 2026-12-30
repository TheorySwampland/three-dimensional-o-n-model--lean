module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport of the absolute logarithmic length along the motion.
Both insertion lengths acquire the conformal multiplier. At the
moving probe the result involves the square of the spatial ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {s u : ℝ}

def initialLog (t s : ℝ) (z : Point 2) := t + log (D s ((exp t)⁻¹ • z))

theorem lengthLog_zero (t : ℝ) (hs : 0 ≤ s) (x z : Point 2) :
    lengthLog t s x 0 z = initialLog (shiftTime t s x) s z := by
  have hu : U s x 0 = D s x := by simp [U]
  rw [lengthLog, initialLog, hu, zero_smul, add_zero, exp_shiftTime t hs]
  rfl

theorem exp_scaled_length (t : ℝ) (hs : 0 < s) (x z : Point 2) (u : ℝ) :
    exp (lengthLog t s x u (chartScale t s x • z)) =
      exp (shiftTime t s x) * movingLength (atPoint s x) u z := by
  have hd := D_pos hs.le x
  have ha := Q_nonneg hs.le x
  have hr := Real.sqrt_pos.mpr hs
  have hv : 0 < 1 + u^2 * Q s x := by positivity
  have he : √s * ((exp t * U s x u)⁻¹ * chartScale t s x) =
      1 + quadratic (u • atPoint s x) := by
    rw [quadratic_smul, quadratic_atPoint hs.le, chartScale, exp_shiftTime t hs.le, U]
    field_simp
  have hw : √s • ((exp t * U s x u)⁻¹ • (chartScale t s x • z) + u • x) =
      (1 + quadratic (u • atPoint s x)) • z - u • atPoint s x := by
    rw [smul_add, smul_smul (exp t * U s x u)⁻¹, smul_smul, he, atPoint,
      neg_smul, smul_neg u, sub_neg_eq_add, smul_comm (√s) u]
  have hq (w : Point 2) : D s w = 1 + quadratic (√s • w) := by
    rw [D, Q, quadratic_smul, Real.sq_sqrt hs.le]
  rw [lengthLog, exp_add, exp_add, exp_log (U_pos hs.le x u), exp_log (D_pos hs.le _),
    hq, hw, movingLength, exp_shiftTime t hs.le, quadratic_smul, quadratic_atPoint hs.le, U]
  ring

theorem length_transport (t : ℝ) (hs : 0 < s) {x z : Point 2}
    (h : 0 < denominator (atPoint s x) z u) :
    lengthLog t s x u (UniqueCFT.specialMap (u • b t s x) (chartScale t s x • z)) =
      initialLog (shiftTime t s x) s (chartScale t s x • z) - log (denominator (atPoint s x) z u) := by
  have hr := Real.sqrt_pos.mpr hs
  have he : (exp (shiftTime t s x))⁻¹ * chartScale t s x = (√s)⁻¹ := by
    rw [chartScale]
    field_simp
  have hp : s * ((√s)⁻¹)^2 = 1 := by rw [inv_pow, Real.sq_sqrt hs.le, mul_inv_cancel₀ hs.ne']
  apply Real.exp_injective
  rw [physical_path t hs, exp_scaled_length t hs, movingLength_path h, initialLog,
    exp_sub, exp_log h, exp_add, exp_log (D_pos hs.le _), smul_smul, he, D, Q,
    quadratic_smul, ← mul_assoc s, hp, one_mul, mul_div_assoc]

theorem moving_length (t : ℝ) (hs : 0 < s) (x : Point 2) (hu : 0 ≤ u) :
    exp (lengthLog t s x u (moving t s x u)) = exp t * J s x u ^ 2 := by
  have hp : 0 < denominator (atPoint s x) (atPoint s x) u := by
    rw [denominator_self]
    have hq := quadratic_nonneg (atPoint s x)
    positivity
  rw [← moving_path t hs, ← initial t hs, physical_path t hs,
    exp_scaled_length t hs, movingLength_path hp, exp_shiftTime t hs.le, denominator_self,
    quadratic_atPoint hs.le, ← D, J, div_pow]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
