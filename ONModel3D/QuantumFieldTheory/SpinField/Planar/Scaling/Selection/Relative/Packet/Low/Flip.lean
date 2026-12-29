module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Rotation.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Chart
import Mathlib.Tactic.FinCases

/-! Every invariant primary up to energy three is even under the
reflection in an arbitrary unit direction. Two coordinate turns
bring the direction to an axis, where the finite group acts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field
open scoped RealInnerProductSpace Topology Classical

open Matrix
open Annulus.Symmetry
open Recovery.Letter.Restart.Symmetry (Signed point matrix matrix_point)
open Stress.Geometry (reflection_apply reflection_orthogonal radius_mulVec)
open Stress.WardFlux.Chart (axis_reflection)

variable {Q : FieldLaw 2} {Δ : ℝ} {u : Point 2} {i j : Fin 3}

private def axisFlip : Axis := (⟨1,fun i => decide (i = 0)⟩ : Axis)⁻¹

private theorem axis_matrix : matrix axisFlip = Stress.reflection (Pi.single 0 1) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [matrix_point]
  change _ = (Stress.reflection (axis 0)).mulVec x
  rw [axis_reflection]
  funext k
  change (axisFlip⁻¹).pull Neg.neg x k = _
  rw [axisFlip,inv_inv]
  by_cases hk : k = 0
  · subst k
    simp [Signed.pull,Signed.twist,axis]
    ring
  simp [Signed.pull,Signed.twist,axis,hk]

private theorem rotate_reflection {R : Stress.Tensor} (hR : R.transpose * R = 1)
    (u y : Point 2) :
    R.mulVec ((Stress.reflection u).mulVec y) =
      (Stress.reflection (R.mulVec u)).mulVec (R.mulVec y) := by
  have hd : R.mulVec u ⬝ᵥ R.mulVec y = u ⬝ᵥ y := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hR,one_mulVec]
  rw [reflection_apply,reflection_apply,radius_mulVec hR,hd,mulVec_sub,mulVec_smul]

variable (s : Radial.System Q Δ) (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ}

private theorem coordinate (hz : z ∈ fixed s ho) :
    spatial (magneticExtension (normalizedKernel Q)) Δ (Stress.reflection (Pi.single 0 1)) z = z := by
  have he := (mem_fixed s ho).mp hz (axisFlip,1)
  rw [action_spatial] at he
  rw [← axis_matrix,← matrix_cube]
  exact he

include s in
private theorem turn_flip (hu : u ≠ 0) (hij : i ≠ j) (θ : ℝ) :
    (turn (magneticExtension (normalizedKernel Q)) Δ i j θ).comp
        (spatial (magneticExtension (normalizedKernel Q)) Δ (Stress.reflection u)) =
      (spatial (magneticExtension (normalizedKernel Q)) Δ (Stress.reflection (plane i j θ u))).comp
        (turn (magneticExtension (normalizedKernel Q)) Δ i j θ) := by
  have hc := s.geometry.conformal
  have hi := plane_orthogonal hij θ
  have hn : plane i j θ u ≠ 0 := by
    intro he
    have hr := Stress.Geometry.radius_mulVec hi u
    rw [plane_mulVec,he,show QFTInfra.Foundation.radius (0 : Point 2) = 0 by simp [radius]] at hr
    exact (Stress.Geometry.radius_pos hu).ne hr
  apply clm_ext_vector
  intro a
  rw [vector_eq_state,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    spatial_state hc (reflection_orthogonal hu) _ a.good,
    turn_state hc hij _ _ (a.good.spatial (reflection_orthogonal hu)),turn_state hc hij _ _ a.good,
    spatial_state hc (reflection_orthogonal hn) _ (a.good.plane hij θ)]
  refine congrArg (state _ _ _) (funext fun k => ?_)
  simp only [Function.comp_apply,← plane_mulVec]
  exact rotate_reflection hi u _

include s in
private theorem undo (hu : u ≠ 0) (hij : i ≠ j) (θ : ℝ)
    (ht : turn (magneticExtension (normalizedKernel Q)) Δ i j θ z = z)
    (h : spatial (magneticExtension (normalizedKernel Q)) Δ
      (Stress.reflection (plane i j θ u)) z = z) :
    spatial (magneticExtension (normalizedKernel Q)) Δ (Stress.reflection u) z = z := by
  have he := DFunLike.congr_fun (turn_flip s hu hij θ) z
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ht,h] at he
  have he' := congrArg (turn (magneticExtension (normalizedKernel Q)) Δ i j (-θ))
    (he.trans ht.symm)
  rwa [← turn_add s.geometry.conformal hij,← turn_add s.geometry.conformal hij,neg_add_cancel,
    turn_zero s.geometry.conformal hij,turn_zero s.geometry.conformal hij] at he'

theorem flip {d : ℝ} (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z) (hu : radius u = 1) :
    spatial (magneticExtension (normalizedKernel Q)) Δ (Stress.reflection u) z = z := by
  have hv {i j : Fin 3} (hij : i < j) (t : ℝ) := Annulus.Symmetry.scalar s ho hd hz.2
    (primary_mem.mpr ⟨mem_eigen.mp hz.1,hl⟩) hij t
  obtain ⟨θ,φ,h⟩ := Physical.Rotation.align hu
  have h0 : u ≠ 0 := by intro he; simp [he,radius] at hu
  have h2 : plane 0 2 θ u ≠ 0 := by
    intro he
    rw [he,show plane 0 1 φ 0 = 0 by simp [plane]] at h
    exact (by simpa using congrFun h 0 : False)
  refine undo s h0 (by decide : (0:Fin 3) ≠ 2) θ (hv (by decide : (0:Fin 3) < 2) θ) ?_
  refine undo s h2 (by decide : (0:Fin 3) ≠ 1) φ (hv (by decide : (0:Fin 3) < 1) φ) ?_
  rw [h]
  exact coordinate s ho hz.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
