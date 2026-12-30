module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
import Mathlib.Tactic.LinearCombination

/-! Rotation of the field in the plane of the time axis and the second axis
of space. A reading at time zero of the half plane where the second axis is
positive becomes a reading of the half plane at the angle of the rotation
above it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction MeasureTheory NonGaussian Set Matrix
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (info evaluate)
open Stress (Tensor)
open Stress.Shear.Net.Law (motion motion_preserving)
open scoped Topology ContDiff

/-- The rotation by θ carries the second axis of space towards the time axis. -/
def tiltMatrix (θ : ℝ) : Tensor :=
  !![Real.cos θ,0,Real.sin θ;0,1,0;-Real.sin θ,0,Real.cos θ]

theorem tiltMatrix_zero (θ : ℝ) (y : Point 2) :
    (tiltMatrix θ *ᵥ y) 0 = Real.cos θ * y 0 + Real.sin θ * y 2 := by
  simp [tiltMatrix, mulVec, dotProduct, Fin.sum_univ_succ]

theorem tiltMatrix_one (θ : ℝ) (y : Point 2) : (tiltMatrix θ *ᵥ y) 1 = y 1 := by
  simp [tiltMatrix, mulVec, dotProduct, Fin.sum_univ_succ]

theorem tiltMatrix_two (θ : ℝ) (y : Point 2) :
    (tiltMatrix θ *ᵥ y) 2 = -Real.sin θ * y 0 + Real.cos θ * y 2 := by
  simp [tiltMatrix, mulVec, dotProduct, Fin.sum_univ_succ]

theorem tiltMatrix_transpose (θ : ℝ) : (tiltMatrix θ)ᵀ = tiltMatrix (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tiltMatrix]

theorem tiltMatrix_mul (a b : ℝ) : tiltMatrix a * tiltMatrix b = tiltMatrix (a+b) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [tiltMatrix, Real.cos_add, Real.sin_add] <;> ring

theorem tiltMatrix_id : tiltMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tiltMatrix]

theorem tiltMatrix_orthogonal (θ : ℝ) : (tiltMatrix θ)ᵀ * tiltMatrix θ = 1 := by
  rw [tiltMatrix_transpose, tiltMatrix_mul, neg_add_cancel, tiltMatrix_id]

theorem tiltMatrix_tilt (a b : ℝ) (y : Point 2) :
    tiltMatrix a *ᵥ (tiltMatrix b *ᵥ y) = tiltMatrix (a+b) *ᵥ y := by
  rw [mulVec_mulVec, tiltMatrix_mul]

theorem tiltMatrix_cancel (θ : ℝ) (y : Point 2) : tiltMatrix (-θ) *ᵥ (tiltMatrix θ *ᵥ y) = y := by
  rw [tiltMatrix_tilt, neg_add_cancel, tiltMatrix_id, one_mulVec]

/-- The rotation as a homeomorphism of points. -/
def tiltPoint (θ : ℝ) : Point 2 ≃ₜ Point 2 where
  toFun y := tiltMatrix θ *ᵥ y
  invFun y := tiltMatrix (-θ) *ᵥ y
  left_inv := tiltMatrix_cancel θ
  right_inv y := by
    change tiltMatrix θ *ᵥ (tiltMatrix (-θ) *ᵥ y) = y
    rw [tiltMatrix_tilt, add_neg_cancel, tiltMatrix_id, one_mulVec]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The test read after the rotation. -/
def tiltTest (θ : ℝ) (f : SpinTest 2) : SpinTest 2 :=
  Stress.Shear.Net.Law.pull 0 (tiltMatrix (-θ)) (tiltMatrix_orthogonal (-θ)) f

theorem tiltTest_apply (θ : ℝ) (f : SpinTest 2) (y : Point 2) :
    tiltTest θ f y = f (tiltMatrix (-θ) *ᵥ y) := by
  rw [tiltTest, Stress.Shear.Net.Law.pull_apply, sub_zero, add_zero]

/-- The rotation of the field. -/
def tiltField (θ : ℝ) : Field 2 ≃ᵐ Field 2 := motion 0 (tiltMatrix θ) (tiltMatrix_orthogonal θ)

theorem tiltField_apply (θ : ℝ) (w : Field 2) (f : SpinTest 2) :
    tiltField θ w f = w (tiltTest θ f) := by
  change w _ = w _
  refine congrArg w (SchwartzMap.ext fun y => ?_)
  rw [tiltTest_apply]
  exact (Stress.Shear.Net.Law.pull_apply 0 _ _ f y).trans
    (by rw [sub_zero, add_zero, tiltMatrix_transpose])

theorem tiltField_add (a b : ℝ) (w : Field 2) : tiltField a (tiltField b w) = tiltField (a+b) w := by
  apply ContinuousLinearMap.ext
  intro f
  rw [tiltField_apply, tiltField_apply, tiltField_apply]
  refine congrArg w (SchwartzMap.ext fun y => ?_)
  rw [tiltTest_apply, tiltTest_apply, tiltTest_apply, tiltMatrix_tilt, neg_add]

theorem tiltField_zero (w : Field 2) : tiltField 0 w = w := by
  apply ContinuousLinearMap.ext
  intro f
  rw [tiltField_apply]
  refine congrArg w (SchwartzMap.ext fun y => ?_)
  rw [tiltTest_apply, neg_zero, tiltMatrix_id, one_mulVec]

theorem tiltField_symm (θ : ℝ) (w : Field 2) : (tiltField θ).symm w = tiltField (-θ) w :=
  (tiltField θ).symm_apply_eq.mpr (by rw [tiltField_add, add_neg_cancel, tiltField_zero])

/-- A reading of the region D becomes a reading of the rotated region. -/
theorem tiltField_info {θ : ℝ} {D D' : Set (Point 2)} (h : ∀ y ∈ D, tiltMatrix θ *ᵥ y ∈ D') :
    @Measurable _ _ (info D') (info D) (tiltField θ) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info D'
  refine Measurable.of_eval fun f => ?_
  have he : ⇑(tiltTest θ f.val) = ⇑f.val ∘ tiltPoint (-θ) := funext (tiltTest_apply θ f.val)
  have hs : tsupport ⇑(tiltTest θ f.val) ⊆ D' := by
    rw [he, tsupport_comp_eq_preimage]
    intro y hy
    have hh := h _ (f.property.2 hy)
    change tiltMatrix θ *ᵥ (tiltMatrix (-θ) *ᵥ y) ∈ D' at hh
    rwa [tiltMatrix_tilt, add_neg_cancel, tiltMatrix_id, one_mulVec] at hh
  have hc : HasCompactSupport ⇑(tiltTest θ f.val) := by
    rw [he]
    exact f.property.1.comp_homeomorph _
  change Measurable fun w => tiltField θ w f.val
  simp only [tiltField_apply]
  exact evaluate hc hs

/-- Rotations preserve a cluster law. -/
theorem tilt_preserving {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (θ : ℝ) :
    MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure := by
  obtain ⟨M,W,hw⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp hQ
  exact motion_preserving 0 _ _ (FirstZero.cluster_regular hν hS hp hQ) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
