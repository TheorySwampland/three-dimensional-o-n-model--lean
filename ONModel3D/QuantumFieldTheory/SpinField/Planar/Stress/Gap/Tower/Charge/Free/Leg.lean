module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Dilation

/-! # Single magnetic leg derivatives for the translated and dilated chart -/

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

open WardFlux (jac)

local notation "p₀" => basis 2

variable {a : Space} {f : ℝ → Space} {b : Space} {s : ℝ}

theorem position_deriv (hf : HasDerivAt f b s) (ha : f s ≠ -p₀) :
    HasDerivAt (fun r => point (fromChart p₀ (f r)))
      (point (quadratic (fromChart p₀ (f s)-p₀) (turn p₀ b))) s :=
  point.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (from_deriv hf ha)

theorem translation_position (ha : a ≠ -p₀) (i : Fin 3) :
    HasDerivAt (fun r : ℝ => point (fromChart p₀ (a+r • basis i)))
      (translation i (point (fromChart p₀ a))) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const (basis i)).const_add a
  have he := position_deriv h (by simpa using ha)
  simpa only [one_smul,zero_smul,add_zero,push_basis] using he

theorem translation_weight (ha : a ≠ -p₀) (i : Fin 3) (δ : ℝ) :
    HasDerivAt (fun r : ℝ => ‖a+r • basis i+p₀‖ ^ (-2*δ))
      (‖a+p₀‖ ^ (-2*δ) * (δ/3 * ∑ k, jac (translation i) (point (fromChart p₀ a)) k k)) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const (basis i)).const_add a
  have he := weight_deriv h (by simpa using ha) δ
  simp only [one_smul,zero_smul,add_zero] at he
  refine he.congr_deriv ?_
  simp only [← rate_basis,Fin.sum_univ_three]
  ring

theorem dilation_position (ha : a ≠ -p₀) :
    HasDerivAt (fun r : ℝ => point (fromChart p₀ (r • a)))
      (dilation (point (fromChart p₀ a))) 1 := by
  have h := (hasDerivAt_id' (1:ℝ)).smul_const a
  have he := position_deriv h (by simpa using ha)
  simpa only [one_smul,push_radial ha] using he

theorem dilation_weight (ha : a ≠ -p₀) (δ : ℝ) :
    HasDerivAt (fun r : ℝ => r^δ * ‖r • a+p₀‖ ^ (-2*δ))
      (‖a+p₀‖ ^ (-2*δ) * (δ/3 * ∑ k, jac dilation (point (fromChart p₀ a)) k k)) 1 := by
  have h := (hasDerivAt_id' (1:ℝ)).smul_const a
  have he := weight_deriv h (by simpa using ha) δ
  have hp := (hasDerivAt_id' (1:ℝ)).rpow_const (p := δ) (Or.inl one_ne_zero)
  refine (hp.mul he).congr_deriv ?_
  simp only [one_smul,Real.one_rpow,← rate_radial ha,Fin.sum_univ_three]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
