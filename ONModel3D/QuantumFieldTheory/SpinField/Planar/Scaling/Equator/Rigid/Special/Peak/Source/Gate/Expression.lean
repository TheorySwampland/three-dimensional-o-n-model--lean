module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Coefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra of a chart change near the angular reference point.
The change of the second mark is exactly the quotient of the two
relative factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Real Motion
open QFTInfra.Foundation (Point radius)

theorem polynomial_shift (e d : Coefficient) (a : ℝ) (v : Point 2) :
    polynomial (a • (e-d)) v - 1 = a*(polynomial e v - polynomial d v) := by
  simp only [polynomial,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_dotProduct,
    sub_dotProduct,smul_eq_mul]
  ring

theorem displacement_eq (e d : Coefficient) (a z v : Point 2) (K r : ℝ)
    (hd : 0 < polynomial d v) :
    displacement ((d,e,depth a • (e-d),r),parameters a z K) v =
      (polynomial d v * (depth (a+z))⁻¹) • (a+r • v + (polynomial e v / polynomial d v) • z) := by
  have hp := depth_pos a
  simp only [displacement,parameters,polynomial_shift]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

def ratio (t s u : ℝ) (x : Point 2) := √s * (exp t * U s x u)⁻¹

theorem ratio_pos (t : ℝ) {s : ℝ} (hs : 0 < s) (u : ℝ) (x : Point 2) :
    0 < ratio t s u x := mul_pos (sqrt_pos.mpr hs) (inv_pos.mpr (mul_pos (exp_pos _) (U_pos hs.le x u)))

theorem U_eq (s u : ℝ) (x : Point 2) : U s x u = D s x / D (u^2*s) x := by
  unfold U D Q
  rw [mul_assoc]

theorem ratio_change (t : ℝ) {s : ℝ} (hs : 0 < s) (u : ℝ) (x : Point 2)
    (A : ℝ) (v : Point 2) :
    ratio t s u (x+A • v) =
      polynomial (coeff (u^2*s) x A) v / polynomial (coeff s x A) v * ratio t s u x := by
  have he : 0 ≤ u^2*s := by positivity
  have h₀ := D_pos hs.le x
  have h₁ := D_pos he x
  have h₂ := factor_pos hs.le x A v
  have h₃ := factor_pos he x A v
  rw [ratio,ratio,U_eq,U_eq,factor hs.le,factor he]
  field_simp

theorem length (t : ℝ) {s : ℝ} (hs : 0 < s) (u : ℝ) (x y : Point 2) :
    exp (lengthLog t s x u y) =
      exp t * U s x u * (1+quadratic (mark s u x + ratio t s u x • y)) := by
  rw [lengthLog,exp_add,exp_add,exp_log (U_pos hs.le x u),exp_log (D_pos hs.le _),
    mark,ratio,← smul_smul,← smul_smul,← smul_add,quadratic_smul,Real.sq_sqrt hs.le,add_comm (u • x)]
  rfl

def amplitude (t s ε u : ℝ) (x y : Point 2) :=
  s * radius y^2 / ε / (exp t * D s x)^2 * D (u^2*s) x

theorem amplitude_nonneg (t : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (u : ℝ) (x y : Point 2) : 0 ≤ amplitude t s ε u x y :=
  mul_nonneg (by positivity) (D_pos (by positivity) _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end
