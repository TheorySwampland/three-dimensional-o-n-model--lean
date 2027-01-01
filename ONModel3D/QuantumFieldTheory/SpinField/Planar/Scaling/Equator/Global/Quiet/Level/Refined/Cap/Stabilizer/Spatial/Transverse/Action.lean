module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn

/-! The orthogonal action on magnetic point states is multiplicative on the completed radial Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse

open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (axis)
open Stress (Tensor reflection)
open Stress.Geometry (radius_sq radius_pos reflection_apply reflection_orthogonal reflection_symm)
open Stress.WardFlux.Chart (axis_reflection axis_ne reflection_scale)
open Matrix

variable {A B : Tensor} {x y : Point 2}

open Critical
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field
open Stress.Insertion.Radial (spatial clm_ext_vector vector_eq_state spatial_state)

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)

include s

theorem identity (v : E) : spatial G₀ Δ (1:Tensor) v = v := by
  have he : spatial G₀ Δ (1:Tensor) = ContinuousLinearMap.id ℝ E := by
    apply clm_ext_vector
    intro a
    rw [vector_eq_state,spatial_state s.geometry.conformal (by simp) _ a.good,
      ContinuousLinearMap.id_apply]
    simp only [Function.comp_def,one_mulVec]
  exact DFunLike.congr_fun he v

theorem compose (hA : Aᵀ*A = 1) (hB : Bᵀ*B = 1) (v : E) :
    spatial G₀ Δ (A*B) v = spatial G₀ Δ A (spatial G₀ Δ B v) := by
  have he : spatial G₀ Δ (A*B) = (spatial G₀ Δ A).comp (spatial G₀ Δ B) := by
    apply clm_ext_vector
    intro a
    rw [vector_eq_state,ContinuousLinearMap.comp_apply,spatial_state s.geometry.conformal
      (product hA hB) _ a.good,spatial_state s.geometry.conformal hB _ a.good,
      spatial_state s.geometry.conformal hA _ (a.good.spatial hB)]
    simp only [Function.comp_def,mulVec_mulVec]
  exact DFunLike.congr_fun he v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse
end
