module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
import Mathlib.Tactic.FinCases

/-! An axis-preserving, inversion-even radial primary has no spin-one component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open Critical Real QFTInfra.CFT
open Stress.Insertion.Radial
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open scoped Matrix

variable {Q : FieldLaw 2} {Δ d : ℝ}
local notation "G" => Stress.magneticExtension (normalizedKernel Q)

theorem invert (s : System Q Δ) {B : Stress.Tensor} (hB : B.transpose * B = 1)
    (v : Space G Δ) :
    spatial G Δ B (spatial G Δ (-1) v) = spatial G Δ (-B) v := by
  have hi : (-1 : Stress.Tensor).transpose * (-1) = 1 := by simp
  have he : (spatial G Δ B).comp (spatial G Δ (-1)) = spatial G Δ (-B) := by
    apply clm_ext_vector
    intro w
    rw [ContinuousLinearMap.comp_apply,vector_eq_state,spatial_state s.geometry.conformal hi _ w.good,
      spatial_state s.geometry.conformal hB _ (w.good.spatial hi),
      spatial_state s.geometry.conformal (show (-B).transpose * (-B) = 1 by simpa using hB) _ w.good]
    congr 1
    funext t
    simp [Matrix.neg_mulVec,Matrix.mulVec_neg]
  exact DFunLike.congr_fun he v

theorem one (s : System Q Δ) (v : Primary G Δ d)
    (hc : (angles s.geometry.conformal s.geometry.bounded d).C v = (2:ℝ) • v)
    (hf : ∀ B : Stress.Tensor, B.transpose * B = 1 → B.mulVec (axis 0) = axis 0 →
      spatial G Δ B v.val = v.val)
    (ht : spatial G Δ (-1) v.val = v.val) : v = 0 := by
  let A := angles s.geometry.conformal s.geometry.bounded d
  let R := turns s.geometry.conformal s.geometry.bounded d
  have hz : A.Z v = 0 := by
    refine (R.Z.velocity v).unique ((hasDerivAt_const 0 v).congr_of_eventuallyEq ?_)
    refine Filter.Eventually.of_forall fun t => Subtype.ext ?_
    exact hf _ (plane_orthogonal (by decide : (1:Fin 3) ≠ 2) (-t)) (by
      rw [plane_mulVec]
      simp [plane,axis])
  apply fixed_zero R.X (axial_square A hc hz)
  refine Subtype.ext ?_
  let B := planeFrame 0 1 (-π)
  have hb : B.transpose * B = 1 := plane_orthogonal (by decide) _
  have he : (-B).mulVec (axis 0) = axis 0 := by
    unfold B
    rw [Matrix.neg_mulVec,plane_mulVec]
    ext i
    fin_cases i <;> norm_num [plane,axis,Pi.single_apply]
  change spatial G Δ B v.val = v.val
  exact (congrArg (spatial G Δ B) ht.symm).trans
    ((invert s hb v.val).trans (hf _ (by simpa using hb) he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
