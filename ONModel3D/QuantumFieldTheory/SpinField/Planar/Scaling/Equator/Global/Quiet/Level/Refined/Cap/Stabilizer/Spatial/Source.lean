module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Plane
import Mathlib.Tactic.FinCases

/-! A spatial rotation pulls a compact positive source back by the transpose matrix. On magnetic vectors this is the existing action of the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space)
open Scalar (Test)
open Stress (Tensor)
open Stress.Insertion.Radial (planeFrame)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ θ : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {B : Tensor}

theorem matrix (θ : ℝ) : turnMatrix (-θ) = planeFrame 1 2 θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnMatrix,planeFrame]

def change (θ : ℝ) : Point 2 ≃ₜ Point 2 where
  toFun y := turnMatrix θ *ᵥ y
  invFun y := turnMatrix (-θ) *ᵥ y
  left_inv y := by
    change turnMatrix (-θ) *ᵥ (turnMatrix θ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec,turnMatrix_neg,Matrix.one_mulVec]
  right_inv y := by
    change turnMatrix θ *ᵥ (turnMatrix (-θ) *ᵥ y) = y
    rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp (turnMatrix_neg θ),Matrix.one_mulVec]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem support (a : Test Q c) (θ : ℝ) :
    HasCompactSupport (fun y => a.f (turnMatrix θ *ᵥ y)) :=
  a.support.comp_homeomorph (change θ)

def source (a : Test Q c) (θ : ℝ) : RealTest :=
  (support a θ).toSchwartzMap
    ((a.f.smooth ⊤).comp (Matrix.mulVecLin (turnMatrix θ)).toContinuousLinearMap.contDiff)

theorem value (a : Test Q c) (θ : ℝ) (y : Field 2) :
    Level.value c (source a θ) y = Level.value c a.f (turnField θ y) := by
  change c*y (componentTest 0 (source a θ)) = c*turnField θ y (componentTest 0 a.f)
  rw [turnField_apply]
  refine congrArg (c * ·) (congrArg y (SchwartzMap.ext fun x => ?_))
  rw [turnTest_apply,componentTest_apply,componentTest_apply]
  rfl

def spin (k : Keeps Q (turnField θ)) (a : Test Q c) : Test Q c where
  f := source a θ
  support := support a θ
  positive _ := a.positive _
  upper y hy := by
    have hs : tsupport ⇑(source a θ) ⊆ change θ ⁻¹' tsupport ⇑a.f :=
      closure_minimal (fun _ h => subset_closure h)
        ((isClosed_tsupport _).preimage (change θ).continuous)
    have he : 0 < (turnMatrix θ *ᵥ y) 0 := a.upper _ (hs hy)
    rwa [turnMatrix_time] at he
  finite := by
    simp only [value]
    exact a.finite.comp_measurePreserving k.preserving

theorem spin_value (k : Keeps Q (turnField θ)) (a : Test Q c) (x : Point 2) :
    (spin k a).f x = a.f ((planeFrame 1 2 θ)ᵀ *ᵥ x) := by
  rw [← matrix,turnMatrix_transpose]
  rfl

theorem spin_wave (k : Keeps Q (turnField θ)) (a : Test Q c) :
    (spin k a).wave = k.act a.wave := by
  rw [Scalar.Test.wave,Scalar.Test.wave,expVector,expVector,Keeps.act_project]
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [lift_ae (spin k a).finite,k.lift_ae (Level.lift a.finite),
    k.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae a.finite)] with y h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  exact congrArg (fun r : ℝ => (Real.exp r : ℂ)) (value a θ y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial
end
