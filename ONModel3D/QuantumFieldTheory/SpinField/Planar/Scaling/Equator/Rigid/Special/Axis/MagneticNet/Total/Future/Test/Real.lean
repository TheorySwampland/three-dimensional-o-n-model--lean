module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Apply the same approximation to a real-linear Schwartz functional. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (Plane)
open Recovery.Plane (future)
open scoped Topology

private def reTest : SchwartzMap (Point 2) ℂ →L[ℝ] RealTest :=
  SchwartzMap.postcompCLM Complex.reCLM

private def imTest : SchwartzMap (Point 2) ℂ →L[ℝ] RealTest :=
  SchwartzMap.postcompCLM Complex.imCLM

private def complexifyFunctional (L : RealTest →L[ℝ] ℂ) :
    SchwartzMap (Point 2) ℂ →L[ℂ] ℂ where
  toFun f := L (reTest f) + Complex.I * L (imTest f)
  map_add' f g := by simp only [map_add]; ring
  map_smul' z f := by
    have hr : reTest (z • f) = z.re • reTest f - z.im • imTest f := by
      ext x
      exact Complex.mul_re z (f x)
    have hi : imTest (z • f) = z.re • imTest f + z.im • reTest f := by
      ext x
      exact Complex.mul_im z (f x)
    change L (reTest (z • f)) + Complex.I * L (imTest (z • f)) =
      z * (L (reTest f) + Complex.I * L (imTest f))
    rw [hr,hi,map_sub,map_add]
    simp only [map_smul,Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im z]
    linear_combination -(z.im : ℂ) * L (imTest f) * Complex.I_mul_I
  cont := (L.continuous.comp reTest.continuous).add
    (continuous_const.mul (L.continuous.comp imTest.continuous))

private theorem complexifyFunctional_apply (L : RealTest →L[ℝ] ℂ) (f : RealTest) :
    complexifyFunctional L (JointField.complexify f) = L f := by
  have hr : reTest (JointField.complexify f) = f :=
    SchwartzMap.ext fun x => Complex.ofReal_re (f x)
  have hi : imTest (JointField.complexify f) = 0 :=
    SchwartzMap.ext fun x => Complex.ofReal_im (f x)
  change L (reTest (JointField.complexify f)) + Complex.I * L (imTest (JointField.complexify f)) = _
  rw [hr,hi,map_zero,mul_zero,add_zero]

theorem future_test_zero {f : RealTest} (hfc : HasCompactSupport ⇑f) (hf : tsupport ⇑f ⊆ future)
    (L : RealTest →L[ℝ] ℂ) (S : Finset ℝ)
    (h : ∀ (k : ℕ) (a : ℝ), 0 < a → a ∉ S → ∀ y : Plane,
      Tendsto (fun n => L (independentSlab n k a y)) atTop (𝓝 0))
    (hb : ∀ k : ℕ, ∃ B : ℝ, ∀ (n : ℕ) (a : ℝ), 0 < a → a ∉ S → ∀ y : Plane,
      ‖L (independentSlab n k a y)‖ ≤ B) :
    L f = 0 := by
  have hs : Function.support ⇑(JointField.complexify f) = Function.support ⇑f := by
    ext x
    change ((f x : ℂ) ≠ 0) ↔ f x ≠ 0
    simp
  have hf' : tsupport ⇑(JointField.complexify f) ⊆ future := by
    rw [tsupport,hs]
    exact hf
  rw [← complexifyFunctional_apply L f]
  refine future_test_zero_complex (compact_complexify f hfc) hf' (complexifyFunctional L) S ?_ ?_
  · simpa only [complexifyFunctional_apply] using h
  · simpa only [complexifyFunctional_apply] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
