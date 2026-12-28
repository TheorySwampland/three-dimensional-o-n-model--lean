module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Slot

/-! # Differentiating the inverse chart and the magnetic density -/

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

local notation "p₀" => basis 2

variable {f : ℝ → Space} {b : Space} {s : ℝ}

theorem from_formula (a : Space) :
    fromChart p₀ a = p₀ - (‖a+p₀‖^2)⁻¹ • turn p₀ (a+p₀) := by
  simp [fromChart, EuclideanGeometry.inversion_def,one_div]

theorem from_inner (a b : Space) :
    ⟪fromChart p₀ a - p₀, turn p₀ b⟫_ℝ =
      -(‖a+p₀‖^2)⁻¹ * ⟪a+p₀,b⟫_ℝ := by
  rw [from_formula,sub_right_comm,sub_self,zero_sub,inner_neg_left,real_inner_smul_left,
    LinearIsometryEquiv.inner_map_map,neg_mul]

theorem from_deriv (hf : HasDerivAt f b s) (ha : f s ≠ -p₀) :
    HasDerivAt (fun r => fromChart p₀ (f r))
      (quadratic (fromChart p₀ (f s)-p₀) (turn p₀ b)) s := by
  have h : f s + p₀ ≠ 0 := fun he => ha (eq_neg_of_add_eq_zero_left he)
  have hn := norm_ne_zero_iff.mpr h
  have hg := hf.add_const p₀
  have ht := (turn p₀).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hg
  have hv := (hg.norm_sq.inv (pow_ne_zero 2 hn)).smul ht
  simp_rw [from_formula]
  refine (hv.const_sub p₀).congr_deriv ?_
  have he : ‖p₀ - (‖f s+p₀‖^2)⁻¹ • turn p₀ (f s+p₀) - p₀‖ = ‖f s+p₀‖⁻¹ := by
    rw [← from_formula,← dist_eq_norm,Gap.Free.Motion.distance_second]
  rw [quadratic,he,← from_formula,from_inner,from_formula,
    sub_right_comm p₀ _ p₀,sub_self,zero_sub,inv_pow]
  change -((‖f s+p₀‖^2)⁻¹ • turn p₀ b +
    (-(2 * ⟪f s+p₀,b⟫_ℝ) / (‖f s+p₀‖^2)^2) • turn p₀ (f s+p₀)) = _
  rw [div_eq_mul_inv,← inv_pow]
  module

theorem norm_weight (a : Space) (δ : ℝ) : ‖a+p₀‖ ^ (-2*δ) = (‖a+p₀‖^2) ^ (-δ) := by
  rw [show -2*δ = (2:ℝ)*(-δ) by ring,Real.rpow_mul (norm_nonneg _)]
  norm_num

theorem weight_deriv (hf : HasDerivAt f b s) (ha : f s ≠ -p₀) (δ : ℝ) :
    HasDerivAt (fun r => ‖f r+p₀‖ ^ (-2*δ))
      (δ * (2 * ⟪fromChart p₀ (f s) - p₀, turn p₀ b⟫_ℝ) * ‖f s+p₀‖ ^ (-2*δ)) s := by
  have h : f s + p₀ ≠ 0 := fun he => ha (eq_neg_of_add_eq_zero_left he)
  have hn := pow_pos (norm_pos_iff.mpr h) 2
  simp_rw [norm_weight]
  refine ((hf.add_const p₀).norm_sq.rpow_const (p := -δ) (Or.inl hn.ne')).congr_deriv ?_
  rw [from_inner,Real.rpow_sub_one hn.ne']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
