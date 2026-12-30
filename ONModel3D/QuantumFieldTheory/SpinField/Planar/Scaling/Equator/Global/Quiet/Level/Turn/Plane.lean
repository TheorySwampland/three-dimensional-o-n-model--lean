module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
import Mathlib.Analysis.Complex.Isometry

/-! Rotations of the field about the time axis preserve a cluster law and its
time-zero record. They carry the trace of a window to the trace of the
rotated window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Set Matrix
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Recovery.Plane (space)
open Recovery.Strong.Magnetic (info evaluate)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Stress (Tensor)
open Stress.Shear.Net.Law (motion motion_preserving)
open scoped Topology ContDiff

/-- The rotation of the coordinate plane. -/
def turnPlane (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  (Complex.orthonormalBasisOneI.repr.symm.trans (rotation (Circle.exp θ))).trans
    Complex.orthonormalBasisOneI.repr

theorem turnPlane_zero (θ : ℝ) (x : Plane) :
    turnPlane θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by
  obtain ⟨z,rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective x
  simp [turnPlane,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

theorem turnPlane_one (θ : ℝ) (x : Plane) :
    turnPlane θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by
  obtain ⟨z,rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective x
  simp [turnPlane,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  ring

theorem turnPlane_swap (θ : ℝ) (x : Plane) :
    turnPlane (-θ) (Transfer.swap x) = Transfer.swap (turnPlane θ x) := by
  ext i
  fin_cases i
  · change turnPlane (-θ) (Transfer.swap x) 0 = Transfer.swap (turnPlane θ x) 0
    rw [turnPlane_zero,Transfer.swap_zero,Transfer.swap_zero,Transfer.swap_one,turnPlane_one,
      Real.cos_neg,Real.sin_neg]
    ring
  · change turnPlane (-θ) (Transfer.swap x) 1 = Transfer.swap (turnPlane θ x) 1
    rw [turnPlane_one,Transfer.swap_one,Transfer.swap_zero,Transfer.swap_one,turnPlane_zero,
      Real.cos_neg,Real.sin_neg]
    ring

/-- The matrix of the rotation about the time axis. -/
def turnMatrix (θ : ℝ) : Tensor :=
  !![1,0,0;0,Real.cos θ,-Real.sin θ;0,Real.sin θ,Real.cos θ]

theorem turnMatrix_transpose (θ : ℝ) : (turnMatrix (-θ))ᵀ = turnMatrix θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnMatrix]

theorem turnMatrix_orthogonal (θ : ℝ) : (turnMatrix θ)ᵀ * turnMatrix θ = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [turnMatrix] <;>
    first | (ring; done) | linear_combination h

theorem turnMatrix_neg (θ : ℝ) : turnMatrix (-θ) * turnMatrix θ = 1 := by
  have h := turnMatrix_transpose (-θ)
  rw [neg_neg] at h
  rw [← h]
  exact turnMatrix_orthogonal θ

theorem turnMatrix_time (θ : ℝ) (y : Point 2) : (turnMatrix θ *ᵥ y) 0 = y 0 := by
  simp [turnMatrix,mulVec,dotProduct,Fin.sum_univ_succ]

theorem turnMatrix_axis (θ s : ℝ) :
    turnMatrix θ *ᵥ (Pi.single 0 s : Point 2) = Pi.single 0 s := by
  ext i
  fin_cases i <;> simp [turnMatrix]

theorem event_turn (θ : ℝ) (y : Point 2) :
    Reading.event (turnMatrix θ *ᵥ y) = (y 0,turnPlane θ (Reading.event y).2) := by
  refine Prod.ext (turnMatrix_time θ y) ?_
  ext i
  fin_cases i
  · refine Eq.trans ?_ (turnPlane_zero θ _).symm
    change (turnMatrix θ *ᵥ y) 1 = Real.cos θ * y 1 - Real.sin θ * y 2
    simp [turnMatrix,mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  · refine Eq.trans ?_ (turnPlane_one θ _).symm
    change (turnMatrix θ *ᵥ y) 2 = Real.sin θ * y 1 + Real.cos θ * y 2
    simp [turnMatrix,mulVec,dotProduct,Fin.sum_univ_succ]

/-- The rotation of the field about the time axis. -/
def turnField (θ : ℝ) : Field 2 ≃ᵐ Field 2 := motion 0 (turnMatrix (-θ)) (turnMatrix_orthogonal (-θ))

/-- The rotated test. -/
def turnTest (θ : ℝ) (f : SpinTest 2) : SpinTest 2 :=
  Stress.Shear.Net.Law.pull 0 (turnMatrix θ) (turnMatrix_orthogonal θ) f

theorem turnTest_apply (θ : ℝ) (f : SpinTest 2) (y : Point 2) :
    turnTest θ f y = f (turnMatrix θ *ᵥ y) := by
  rw [turnTest,Stress.Shear.Net.Law.pull_apply,sub_zero,add_zero]

theorem turnField_apply (θ : ℝ) (w : Field 2) (f : SpinTest 2) :
    turnField θ w f = w (turnTest θ f) := by
  change w _ = w _
  refine congrArg w (SchwartzMap.ext fun y => ?_)
  rw [turnTest_apply]
  exact (Stress.Shear.Net.Law.pull_apply 0 _ _ f y).trans
    (by rw [sub_zero,add_zero,turnMatrix_transpose])

theorem turnField_symm (θ : ℝ) (w : Field 2) : (turnField θ).symm w = turnField (-θ) w := by
  apply ContinuousLinearMap.ext
  intro f
  rw [turnField_apply]
  rfl

theorem turnField_move (θ s : ℝ) (w : Field 2) :
    turnField θ (Selection.Letter.Packet.Field.Annulus.move (Pi.single 0 s) w) =
      Selection.Letter.Packet.Field.Annulus.move (Pi.single 0 s) (turnField θ w) := by
  apply ContinuousLinearMap.ext
  intro f
  rw [turnField_apply]
  change w (SchwartzMap.compSubConstCLM ℝ (Pi.single 0 s) (turnTest θ f)) =
    turnField θ w (SchwartzMap.compSubConstCLM ℝ (Pi.single 0 s) f)
  rw [turnField_apply]
  refine congrArg w (SchwartzMap.ext fun y => ?_)
  rw [SchwartzMap.compSubConstCLM_apply,turnTest_apply,turnTest_apply,
    SchwartzMap.compSubConstCLM_apply,mulVec_sub,turnMatrix_axis]

theorem turnField_record (θ : ℝ) : @Measurable _ _ zeroRecord zeroRecord (turnField θ) := by
  let e : Point 2 ≃ₜ Point 2 :=
    { toFun := fun y => turnMatrix θ *ᵥ y
      invFun := fun y => turnMatrix (-θ) *ᵥ y
      left_inv := fun y => by
        change turnMatrix (-θ) *ᵥ (turnMatrix θ *ᵥ y) = y
        rw [mulVec_mulVec,turnMatrix_neg,one_mulVec]
      right_inv := fun y => by
        change turnMatrix θ *ᵥ (turnMatrix (-θ) *ᵥ y) = y
        rw [mulVec_mulVec,mul_eq_one_comm.mp (turnMatrix_neg θ),one_mulVec]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hinfo (D : Set (Point 2)) (hD : ∀ y, turnMatrix θ *ᵥ y ∈ D → y ∈ D) :
      @Measurable _ _ (info D) (info D) (turnField θ) := by
    unfold info
    apply measurable_comap_iff.mpr
    let _ : MeasurableSpace (Field 2) := info D
    refine Measurable.of_eval fun f => ?_
    have he : ⇑(turnTest θ f.val) = ⇑f.val ∘ e := funext (turnTest_apply θ f.val)
    have hs : tsupport ⇑(turnTest θ f.val) ⊆ D := by
      rw [he,tsupport_comp_eq_preimage]
      exact fun y hy => hD y (f.property.2 hy)
    have hc : HasCompactSupport ⇑(turnTest θ f.val) := by
      rw [he]
      exact f.property.1.comp_homeomorph e
    change Measurable fun w => turnField θ w f.val
    simp only [turnField_apply]
    exact evaluate hc hs
  intro D hD
  change MeasurableSet[⨅ n, info (Selection.Letter.Packet.Field.Plane.Projection.strip
    Selection.Letter.Packet.Field.Plane.normal 0 (Selection.Letter.Packet.Field.Plane.thickness n))] D at hD
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => hinfo _ (fun y hy => by
    change _ < (turnMatrix θ *ᵥ y) 0 ∧ (turnMatrix θ *ᵥ y) 0 < _ at hy
    rwa [turnMatrix_time] at hy) (MeasurableSpace.measurableSet_iInf.mp hD n)

/-- Rotations preserve a cluster law and its time-zero record. -/
theorem turn_keeps {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (θ : ℝ) : Keeps Q (turnField θ) := by
  obtain ⟨M,W,hw⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp hQ
  refine ⟨motion_preserving 0 _ _ (FirstZero.cluster_regular hν hS hp hQ) hw,turnField_record θ,?_⟩
  rw [show ⇑(turnField θ).symm = turnField (-θ) from funext (turnField_symm θ)]
  exact turnField_record (-θ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
