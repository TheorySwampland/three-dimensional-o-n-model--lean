module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Push

/-! # Dilation in the inverse chart -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

open WardFlux (jac jac_id)
open WardFlux.Single (Killing)
open Tier.Ward.Velocity (D K)

local notation "p₀" => basis 2

variable {a : Space}

theorem from_radial_inner (ha : a ≠ -p₀) :
    ⟪fromChart p₀ a - p₀, turn p₀ (a+p₀)⟫_ℝ = -1 := by
  have h : a+p₀ ≠ 0 := fun hh => ha (eq_neg_of_add_eq_zero_left hh)
  rw [from_inner,real_inner_self_eq_norm_sq,neg_mul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))]

theorem from_radial (ha : a ≠ -p₀) :
    quadratic (fromChart p₀ a - p₀) (turn p₀ (a+p₀)) = -(fromChart p₀ a - p₀) := by
  rw [quadratic,from_radial_inner ha,← dist_eq_norm,Gap.Free.Motion.distance_second,
    inv_pow,from_formula]
  module

theorem push_radial (ha : a ≠ -p₀) :
    point (quadratic (fromChart p₀ a-p₀) (turn p₀ a)) = dilation (point (fromChart p₀ a)) := by
  have he : turn p₀ a = turn p₀ (a+p₀) - p₀ := by
    rw [map_add,turn_basis,ite_eq_left rfl,add_sub_cancel_right]
  have hsub (w u v : Space) : quadratic w (u-v) = quadratic w u - quadratic w v := by
    simp only [quadratic,inner_sub_right]
    module
  rw [he,hsub,from_radial ha,map_sub,map_neg,point_quadratic,map_sub,point_axis,
    dilation_center,Pi.add_apply,Pi.neg_apply,center_apply,center_apply,Velocity.field,
    Velocity.field,sub_eq_add_neg]
  rfl

theorem rate_radial (ha : a ≠ -p₀) (k : Fin 3) :
    1 + 2 * ⟪fromChart p₀ a-p₀,turn p₀ a⟫_ℝ = jac dilation (point (fromChart p₀ a)) k k := by
  have he : turn p₀ a = turn p₀ (a+p₀) - p₀ := by
    rw [map_add,turn_basis,ite_eq_left rfl,add_sub_cancel_right]
  rw [he,inner_sub_right,from_radial_inner ha,inner_basis,map_sub,point_axis,Pi.sub_apply,
    dilation,Killing.jac_add D.smooth (K 2).smooth,jac_K,Velocity.field,jac_id]
  simp only [axis,Pi.single_eq_same,ite_true]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
