module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute and unit spherical coordinates along the special
motion. The dilation and both variable length factors share the
same fixed numerator at the initial position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def Q (s : ℝ) (x : Point 2) := s * quadratic x

def D (s : ℝ) (x : Point 2) := 1 + Q s x

def J (s : ℝ) (x : Point 2) (u : ℝ) := D s x / (1 + u * Q s x)

def U (s : ℝ) (x : Point 2) (u : ℝ) := D s x / (1 + u^2 * Q s x)

def b (t s : ℝ) (x : Point 2) := (s * exp (-t) / (4 * D s x)) • x

def moving (t s : ℝ) (x : Point 2) (u : ℝ) := -(exp t * J s x u) • x

def lengthLog (t s : ℝ) (x : Point 2) (u : ℝ) (z : Point 2) :=
  t + log (U s x u) + log (D s ((exp t * U s x u)⁻¹ • z + u • x))

def shiftTime (t s : ℝ) (x : Point 2) := t + log (D s x)

def atPoint (s : ℝ) (x : Point 2) := -√s • x

def chartScale (t s : ℝ) (x : Point 2) := exp (shiftTime t s x) / √s

variable {s u : ℝ}

theorem Q_nonneg (hs : 0 ≤ s) (x : Point 2) : 0 ≤ Q s x :=
  mul_nonneg hs (quadratic_nonneg x)

theorem D_pos (hs : 0 ≤ s) (x : Point 2) : 0 < D s x :=
  add_pos_of_pos_of_nonneg one_pos (Q_nonneg hs x)

theorem J_pos (hs : 0 ≤ s) (x : Point 2) (hu : 0 ≤ u) : 0 < J s x u :=
  div_pos (D_pos hs x) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu (Q_nonneg hs x)))

theorem U_pos (hs : 0 ≤ s) (x : Point 2) (u : ℝ) : 0 < U s x u :=
  div_pos (D_pos hs x) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) (Q_nonneg hs x)))

theorem chartScale_pos (t : ℝ) (hs : 0 < s) (x : Point 2) : 0 < chartScale t s x :=
  div_pos (exp_pos _) (Real.sqrt_pos.mpr hs)

theorem exp_shiftTime (t : ℝ) (hs : 0 ≤ s) (x : Point 2) :
    exp (shiftTime t s x) = exp t * D s x := by
  rw [shiftTime, exp_add, exp_log (D_pos hs x)]

theorem quadratic_atPoint (hs : 0 ≤ s) (x : Point 2) : quadratic (atPoint s x) = Q s x := by
  rw [atPoint, quadratic_smul, neg_sq, Real.sq_sqrt hs, Q]

theorem initial (t : ℝ) (hs : 0 < s) (x : Point 2) :
    chartScale t s x • atPoint s x = -exp (shiftTime t s x) • x := by
  have h := Real.sqrt_pos.mpr hs
  rw [chartScale, atPoint, smul_smul, mul_neg, div_mul_cancel₀ _ h.ne']

theorem b_unit (t : ℝ) (hs : 0 < s) (x : Point 2) :
    b t s x = -(4 * chartScale t s x)⁻¹ • atPoint s x := by
  have hp := D_pos hs.le x
  have hq := Real.sqrt_pos.mpr hs
  rw [b, atPoint, smul_smul, chartScale, exp_shiftTime t hs.le, exp_neg]
  congr 1
  field_simp
  exact (Real.sq_sqrt hs.le).symm

theorem lengthLog_last (t : ℝ) (hs : 0 ≤ s) (x z : Point 2) :
    lengthLog t s x 1 z = t + log (D s ((exp t)⁻¹ • z + x)) := by
  have hu : U s x 1 = 1 := by
    rw [U, one_pow, one_mul, ← D, div_self (D_pos hs x).ne']
  rw [lengthLog, hu, log_one, add_zero, mul_one, one_smul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
