module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.AffineMotion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The derivative of a transported test splits into translation,
dilation, and special conformal terms independent of the two tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open Critical Margin QFTInfra.Foundation
open ConformalFieldTheory.Ward (diamondVariation)
open UniqueCFT.Diamond (time realTimeVector realTimeVariation minkowski)

def translation (F : RealTest) (y : Point 2) := -fderiv ℝ F y time

def dilation (Δ : ℝ) (F : RealTest) (y : Point 2) :=
  -fderiv ℝ F y y - (3-Δ)*F y

def special (Δ : ℝ) (F : RealTest) (y : Point 2) := 2*realTimeVariation Δ F y

def generator (Δ a b : ℝ) (F : RealTest) (y : Point 2) :=
  (a*b*translation F y + (b-a)*dilation Δ F y - special Δ F y) / (a+b)

variable {a b : ℝ} (Δ : ℝ) (hab : 0 < a+b)

private theorem vector_identity (x : Point 2) :
    let y := affine a b hab x
    (a+b) • (((a+b)/2) • (realTimeVector x - (1/2:ℝ) • time)) =
      -(a*b) • time - (b-a) • y + (2:ℝ) • realTimeVector y := by
  funext i
  simp only [realTimeVector,minkowski,affine_apply,Pi.smul_apply,Pi.add_apply,
    Pi.sub_apply,smul_eq_mul]
  fin_cases i <;> simp [time] <;> ring

private theorem derivative_apply (f : RealTest) (x v : Point 2) :
    fderiv ℝ (affineTest Δ hab f) (affine a b hab x) (((a+b)/2) • v) =
      ((a+b)/2)^(Δ-3) * fderiv ℝ f x v := by
  let r := (a+b)/2
  let y := affine a b hab x
  let A := r • ContinuousLinearMap.id ℝ (Point 2)
  have ha : HasFDerivAt (affine a b hab) A x := by
    rw [show ⇑(affine a b hab) = (fun t => Pi.single 0 ((b-a)/2) + A t)
      from funext (affine_apply hab)]
    exact A.hasFDerivAt.const_add _
  have he : ((⇑(affineTest Δ hab f)) ∘ affine a b hab) =
      fun t => r^(Δ-3) • f t := by
    funext t
    rw [Function.comp_apply,affineTest_apply,Homeomorph.symm_apply_apply]
    rfl
  have h := ((affineTest Δ hab f).hasFDerivAt y).comp x ha
  change HasFDerivAt (⇑(affineTest Δ hab f) ∘ ⇑(affine a b hab)) _ x at h
  rw [he] at h
  exact DFunLike.congr_fun (h.unique ((f.hasFDerivAt x).const_smul (r^(Δ-3)))) v

theorem generator_affine (f : RealTest) (x : Point 2) :
    generator Δ a b (affineTest Δ hab f) (affine a b hab x) =
      ((a+b)/2)^(Δ-3) * diamondVariation Δ f x := by
  have he := congrArg (fderiv ℝ (affineTest Δ hab f) (affine a b hab x)) (vector_identity hab x)
  rw [map_smul,derivative_apply Δ hab f] at he
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at he
  rw [generator,translation,dilation,special,realTimeVariation,diamondVariation,
    realTimeVariation,affineTest_apply,Homeomorph.symm_apply_apply,affine_apply_zero,
    div_eq_iff hab.ne']
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
end
