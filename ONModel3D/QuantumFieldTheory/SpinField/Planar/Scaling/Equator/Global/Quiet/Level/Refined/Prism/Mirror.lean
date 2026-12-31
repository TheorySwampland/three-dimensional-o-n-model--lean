module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.External
import Mathlib.Tactic.FinCases

/-! Time reflection on tests preserves mass and implements the
isometry of the field space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Prism

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open Collision.Mirror (point point_apply reflect reflect_apply)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open Recovery.Strong.Magnetic (info info_le)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R A L : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}
    {X : Lp ℝ 2 Q.toMeasure} {F : Point 2 → ℝ} {f : RealTest}

def mirror : Point 2 ≃ₜ Point 2 where
  toFun := point 0
  invFun := point 0
  left_inv x := by ext i; by_cases hi : i = 0 <;> simp [point_apply,hi]
  right_inv x := by ext i; by_cases hi : i = 0 <;> simp [point_apply,hi]
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0 <;> simp only [point_apply,hi,ite_true,ite_false] <;> fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0 <;> simp only [point_apply,hi,ite_true,ite_false] <;> fun_prop

theorem preserved : MeasurePreserving mirror volume volume := by
  let J : Stress.Tensor := !![-1,0,0;0,1,0;0,0,1]
  have h : Jᵀ * J = 1 := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [J,Matrix.one_apply]
  have he : ⇑mirror = J.mulVec := by
    funext x
    change point 0 x = _
    ext i
    fin_cases i <;> simp [point_apply,J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  rw [he]
  exact NonGaussian.Harmonic.Magnetic.preserving h

theorem reflect_mass (f : RealTest) : (∫ x, reflect 0 f x) = ∫ x, f x :=
  preserved.integral_comp mirror.toMeasurableEquiv.measurableEmbedding f

theorem reflect_reading (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (f : RealTest) :
    Lp.compMeasurePreserving _ hr (reading hu f) = reading hu (reflect 0 f) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hr).trans
    ((hr.quasiMeasurePreserving.ae_eq_comp (reading_ae hu f)).trans ?_)
  refine (EventuallyEq.of_eq ?_).trans (reading_ae hu _).symm
  funext w
  change c * zeroMirror w (componentTest 0 f) = c * w (componentTest 0 (reflect 0 f))
  exact congrArg (c * ·) (zeroMirror_component w 0 f)

theorem reflected (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (X : Lp ℝ 2 Q.toMeasure) :
    Quarter.reflection X = ⟪X,Lp.compMeasurePreserving _ hr X⟫_ℝ := by
  rw [Level.Even.inner_eq]
  exact integral_congr_ae ((EventuallyEq.refl _ _).mul (Lp.coeFn_compMeasurePreserving X hr).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Prism
