module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Point

/-! Express the disk row around an arbitrary center using displacement
coordinates and the fixed outer chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Planar.Recovery.Plane.Footprint (planeLift)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Word state vector vector_eq_state)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ} {w : Config 2 n} {r R : Spacing}
    (T : Component Q Δ) (l : Fin n → Fin 2) (z : ℂ)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)

open MeasureTheory Metric

theorem recenter (z : ℂ) (D : ℝ) (F : ℂ → ℝ) :
    (∫ u in ball z D, F u) = ∫ u in ball 0 D, F (u+z) := by
  have hp : MeasurePreserving (MeasurableEquiv.addRight z) volume volume :=
    measurePreserving_add_right volume z
  have hb : MeasurableEquiv.addRight z ⁻¹' ball z D = ball 0 D := by
    ext u
    change u + z ∈ ball z D ↔ u ∈ ball 0 D
    rw [mem_ball,mem_ball,dist_eq_norm,add_sub_cancel_right,dist_zero_right]
  exact (hp.setIntegral_preimage_emb (MeasurableEquiv.addRight z).measurableEmbedding F
    (ball z D) |>.symm).trans (by rw [hb]; rfl)

theorem column (D : ℝ) (r R : Spacing) (v : space Q Δ) :
    ⟪Port.column T z D r R,v⟫ =
      ∫ y in ball 0 D, weight 0 D y * ⟪point T z r R y,v⟫ := by
  rw [Port.column,ContinuousLinearMap.adjoint_inner_left,Component.row,
    real_inner_comm,← integral_inner (T.row_integrable z D r),recenter]
  refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
  rw [real_inner_smul_right,point,ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm,weight,weight,sub_zero,add_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
