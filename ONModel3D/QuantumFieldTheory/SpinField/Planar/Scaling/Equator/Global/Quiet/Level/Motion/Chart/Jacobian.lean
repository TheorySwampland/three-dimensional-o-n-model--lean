module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Chart.Point
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The real and circular charts have exactly the same Jacobian. Both
are local diffeomorphisms at every point for a nonzero angular scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Tube (narrow)
open scoped Real ContDiff Topology

def tangent (b : Bool) (t : ℝ) (x v : Point 2) : Point 2 :=
  ![face b t x 0 * v 1 + face b t x 1 * t * v 0,
    face b t x 1 * v 1 + (if b then -1 else 1) * face b t x 0 * t * v 0, v 2]

theorem tangent_apply (b : Bool) (t : ℝ) (x v : Point 2) :
    fderiv ℝ (face b t) x v = tangent b t x v := by
  refine (((face_smooth b t).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).unique ?_
  have h (i : Fin 3) : HasDerivAt (fun r : ℝ => (x + r • v) i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i)
  have ht := (h 0).const_mul t
  have hr := (h 1).exp
  unfold HasLineDerivAt
  refine hasDerivAt_pi.mpr fun i => ?_
  cases b <;> fin_cases i
  · convert hr.mul ht.sinh using 1 <;> first | rfl | (simp [tangent,face,hyper]; ring)
  · convert hr.mul ht.cosh using 1 <;> first | rfl | (simp [tangent,face,hyper]; ring)
  · exact h 2
  · convert hr.mul ht.sin using 1 <;> first | rfl | (simp [tangent,face,polar]; ring)
  · convert hr.mul ht.cos using 1 <;> first | rfl | (simp [tangent,face,polar]; ring)
  · exact h 2

theorem tangent_matrix (b : Bool) (t : ℝ) (x : Point 2) (i j : Fin 3) :
    LinearMap.toMatrix' (fderiv ℝ (face b t) x).toLinearMap i j = tangent b t x (Pi.single j 1) i :=
  congrFun (tangent_apply b t x (Pi.single j 1)) i

theorem det_face (b : Bool) (t : ℝ) (x : Point 2) :
    (fderiv ℝ (face b t) x).det = t * (Real.exp (x 1))^2 := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix',Matrix.det_fin_three]
  simp only [tangent_matrix]
  cases b <;> simp [tangent,face]
  · linear_combination t * hyper_radius t x
  · linear_combination t * polar_radius t x

theorem face_regular (b : Bool) {t : ℝ} (ht : t ≠ 0) (x : Point 2) :
    ∃ A : Point 2 ≃L[ℝ] Point 2, HasFDerivAt (face b t) (A : Point 2 →L[ℝ] Point 2) x := by
  let L := fderiv ℝ (face b t) x
  have hu : IsUnit L.toLinearMap.det := by
    apply isUnit_iff_ne_zero.mpr
    change (fderiv ℝ (face b t) x).det ≠ 0
    rw [det_face]
    exact mul_ne_zero ht (sq_pos_of_pos (Real.exp_pos _)).ne'
  let A := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have he : (A : Point 2 →L[ℝ] Point 2) = L :=
    ContinuousLinearMap.ext fun y => LinearMap.equivOfIsUnitDet_apply hu y
  refine ⟨A,?_⟩
  rw [he]
  exact ((face_smooth b t).differentiable (by simp) x).hasFDerivAt

theorem face_open (b : Bool) {t : ℝ} (ht : t ≠ 0) : IsOpenMap (face b t) := by
  refine isOpenMap_iff_nhds_le.mpr fun x => ?_
  obtain ⟨A,hA⟩ := face_regular b ht x
  exact (((face_smooth b t).contDiffAt.hasStrictFDerivAt hA (by simp)).map_nhds_eq_of_equiv).ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart
