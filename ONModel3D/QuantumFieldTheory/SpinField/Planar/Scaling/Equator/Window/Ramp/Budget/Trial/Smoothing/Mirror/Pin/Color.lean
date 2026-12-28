module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Definition
import Mathlib.Tactic.Ring

/-! At a quarter turn the two colors exchange roles and the
former transverse signs change sign. A half turn reverses both. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

variable {V : Type}

theorem axial_re (z : Circle) (r : Bool) : XY.re (axial z r) = |XY.re z| * sign r := by
  have hn : XY.re (-z) = -XY.re z := by simp [XY.re]
  by_cases h : 0 ≤ XY.re z
  · cases r <;> simp [axial,h,sign,abs_of_nonneg h,hn]
  cases r <;> simp [axial,h,sign,abs_of_neg (lt_of_not_ge h),hn]

theorem axial_im (z : Circle) (r : Bool) : |XY.im (axial z r)| = |XY.im z| := by
  have h : XY.im (-z) = -XY.im z := by simp [XY.im]
  cases r <;> by_cases e : 0 ≤ XY.re z <;> simp [axial,e,h]

variable (a : V → Circle) (f g : V → V) (u v : V → Bool)

theorem angle_re (i : V) : XY.re (angle a f g u v i) = |XY.re (a i)| * sign (u (f i)) := by
  rw [angle,orient,re_reflect,re_positive,axial_re]

theorem angle_im (i : V) : XY.im (angle a f g u v i) = |XY.im (a i)| * sign (v (g i)) := by
  rw [angle,orient,im_reflect,im_positive,axial_im]

theorem continuous_angle : Continuous (fun a => angle a f g u v) := by
  refine continuous_pi fun i => continuous_induced_rng.mpr ?_
  change Continuous (fun a => (angle a f g u v i : ℂ))
  have hr : Continuous (fun a => XY.re (angle a f g u v i)) := by
    simp only [angle_re]
    exact (XY.continuous_re.comp (continuous_apply i)).abs.mul_const _
  have hi : Continuous (fun a => XY.im (angle a f g u v i)) := by
    simp only [angle_im]
    exact (XY.continuous_im.comp (continuous_apply i)).abs.mul_const _
  simpa only [Function.comp_apply,XY.re,XY.im,Complex.re_add_im] using
    (Complex.continuous_ofReal.comp hr).fun_add
      ((Complex.continuous_ofReal.comp hi).mul_const Complex.I)

theorem angle_neg :
    angle a f g (fun i => !(u i)) (fun i => !(v i)) = - angle a f g u v := by
  have he (r : Bool) : sign (!r) = -sign r := by cases r <;> simp [sign]
  funext i
  apply Circle.ext
  apply Complex.ext
  · change XY.re (angle _ _ _ _ _ i) = XY.re (-angle a f g u v i)
    rw [angle_re,he,Stress.Fixed.Construction.WallGate.Hole.neg_re,angle_re,mul_neg]
  · change XY.im (angle _ _ _ _ _ i) = XY.im (-angle a f g u v i)
    rw [angle_im,he,show ∀ z, XY.im (-z) = -XY.im z by simp [XY.im],angle_im,mul_neg]

theorem turn_re (z : Circle) : XY.re (quarter*z) = -XY.im z := by
  simp [XY.re,XY.im,coe_quarter]

theorem turn_im (z : Circle) : XY.im (quarter*z) = XY.re z := by
  simp [XY.re,XY.im,coe_quarter]

theorem angle_quarter :
    (fun i => quarter * angle a f g u v i) =
      angle (fun i => quarter*a i) g f (fun i => !(v i)) u := by
  have he (r : Bool) : sign (!r) = -sign r := by cases r <;> simp [sign]
  funext i
  apply Circle.ext
  apply Complex.ext
  · change XY.re (quarter * _) = XY.re (angle _ _ _ _ _ i)
    rw [turn_re,angle_im,angle_re,turn_re,he,abs_neg,mul_neg]
  · change XY.im (quarter * _) = XY.im (angle _ _ _ _ _ i)
    rw [turn_im,angle_re,angle_im,turn_im]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
