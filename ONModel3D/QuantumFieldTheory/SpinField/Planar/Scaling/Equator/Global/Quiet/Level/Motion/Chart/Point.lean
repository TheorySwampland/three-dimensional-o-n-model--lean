module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Bridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The two faces of a rapidity chart. On the real edge we use hyperbolic
coordinates and on the middle line the corresponding circular coordinates.
The remaining real edge reverses the sign of the rapidity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Tube (narrow)
open scoped Real ContDiff Topology

def domain : Set (Point 2) := {x | narrow x}

theorem domain_open : IsOpen domain :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const)

def hyper (t : ℝ) (x : Point 2) : Point 2 :=
  ![Real.exp (x 1) * Real.sinh (t * x 0),Real.exp (x 1) * Real.cosh (t * x 0),x 2]

def polar (t : ℝ) (x : Point 2) : Point 2 :=
  ![Real.exp (x 1) * Real.sin (t * x 0),Real.exp (x 1) * Real.cos (t * x 0),x 2]

def face (b : Bool) (t : ℝ) : Point 2 → Point 2 := if b then polar t else hyper t

theorem face_smooth (b : Bool) (t : ℝ) : ContDiff ℝ ∞ (face b t) := by
  rw [contDiff_pi]
  intro i
  cases b <;> fin_cases i <;> simp [face,polar,hyper] <;> fun_prop

theorem hyper_radius (t : ℝ) (x : Point 2) :
    (hyper t x 1)^2 - (hyper t x 0)^2 = (Real.exp (x 1))^2 := by
  simp only [hyper,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,← mul_sub,
    Real.cosh_sq_sub_sinh_sq,mul_one]

theorem polar_radius (t : ℝ) (x : Point 2) :
    (polar t x 0)^2 + (polar t x 1)^2 = (Real.exp (x 1))^2 := by
  simp only [polar,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,← mul_add,
    Real.sin_sq_add_cos_sq,mul_one]

theorem hyper_injective {t : ℝ} (ht : t ≠ 0) : Function.Injective (hyper t) := by
  intro x y h
  have he := hyper_radius t x
  rw [h,hyper_radius] at he
  have ha := (sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mp he
  have h₀ : Real.exp (x 1) * Real.sinh (t * x 0) = Real.exp (y 1) * Real.sinh (t * y 0) :=
    congrFun h 0
  rw [ha] at h₀
  have hu := mul_left_cancel₀ ht (Real.sinh_injective (mul_left_cancel₀ (Real.exp_pos _).ne' h₀))
  funext i
  fin_cases i
  · exact hu
  · exact Real.exp_injective ha.symm
  · exact congrFun h 2

theorem polar_injOn {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : InjOn (polar t) domain := by
  intro x hx y hy h
  have he := polar_radius t x
  rw [h,polar_radius] at he
  have ha := (sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mp he
  have h₀ : Real.exp (x 1) * Real.sin (t * x 0) = Real.exp (y 1) * Real.sin (t * y 0) :=
    congrFun h 0
  rw [ha] at h₀
  have hi (u : Point 2) (hu : u ∈ domain) : t * u 0 ∈ Icc (-(π/2)) (π/2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (mul_nonneg ht.le hu.1.le),
      (mul_le_of_le_one_left hu.1.le ht').trans hu.2.le⟩
  have hu := mul_left_cancel₀ ht.ne'
    (Real.injOn_sin (hi _ hx) (hi _ hy) (mul_left_cancel₀ (Real.exp_pos _).ne' h₀))
  funext i
  fin_cases i
  · exact hu
  · exact Real.exp_injective ha.symm
  · exact congrFun h 2

open Complex

theorem point_real (r : ℝ) (x : Point 2) (i : Fin 3) :
    Tube.point r x i = hyper (Real.exp r) x i := by
  fin_cases i <;> simp [Tube.point,hyper,ofReal_sinh,ofReal_cosh,ofReal_exp]

theorem point_top (r : ℝ) (x : Point 2) (i : Fin 3) :
    Tube.point (r + π * I) x i = hyper (-Real.exp r) x i := by
  fin_cases i <;> simp [Tube.point,hyper,ofReal_sinh,ofReal_cosh,ofReal_exp,exp_add,exp_pi_mul_I]

theorem point_centre (r : ℝ) (x : Point 2) (i : Fin 3) :
    Tube.point (Tube.centre r) x i = lifted 0 (polar (Real.exp r) x) i := by
  have he : exp (Tube.centre r) * x 0 = ((Real.exp r * x 0 : ℝ) : ℂ) * I := by
    rw [Tube.centre,exp_add,ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I,ofReal_mul,ofReal_exp]
    ring
  fin_cases i <;> simp [Tube.point,polar,lifted,he,sinh_mul_I,cosh_mul_I,ofReal_sin,ofReal_cos,
    ofReal_exp]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart
