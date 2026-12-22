module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The differential of a single wave. Besides its distance from the
identity, we bound its variation on the original physical length scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

open Filter
open scoped Topology

variable {θ d : ℝ}

theorem hasFDerivAt_phi (c : Coeff) (θ : ℝ) (hd : 0 < d) (x : Space) :
    HasFDerivAt (phi c θ d)
      (ContinuousLinearMap.id ℝ Space + θ • fderiv ℝ (field c) (d⁻¹ • x)) x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).add
    (((hasFDerivAt_field c (d⁻¹ • x)).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul d⁻¹)).const_smul (θ * d))
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
    mul_assoc θ d, mul_inv_cancel₀ hd.ne', mul_one, ← fderiv_field] at h
  exact h

theorem differentiable_phi (c : Coeff) (θ : ℝ) (hd : 0 < d) :
    Differentiable ℝ (phi c θ d) := fun x => (hasFDerivAt_phi c θ hd x).differentiableAt

theorem fderiv_phi (c : Coeff) (θ : ℝ) (hd : 0 < d) (x : Space) :
    fderiv ℝ (phi c θ d) x =
      ContinuousLinearMap.id ℝ Space + θ • fderiv ℝ (field c) (d⁻¹ • x) :=
  (hasFDerivAt_phi c θ hd x).fderiv

theorem continuous_fderiv_phi (θ : ℝ) (hd : 0 < d) :
    Continuous fun p : Coeff × Space => fderiv ℝ (phi p.1 θ d) p.2 := by
  simp only [fderiv_phi _ _ hd]
  exact continuous_const.add ((continuous_fderiv_field.comp
    (continuous_fst.prodMk (continuous_snd.const_smul d⁻¹))).const_smul θ)

theorem norm_fderiv_phi_error (c : Coeff) (hθ : 0 ≤ θ) (hd : 0 < d) (x : Space) :
    ‖fderiv ℝ (phi c θ d) x - ContinuousLinearMap.id ℝ Space‖ ≤ 12 * θ := by
  rw [fderiv_phi _ _ hd, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ]
  exact (mul_le_mul_of_nonneg_left (norm_fderiv_field_le _ _) hθ).trans_eq (mul_comm _ _)

theorem norm_fderiv_phi_le (c : Coeff) (hθ : 0 ≤ θ) (hd : 0 < d) (x : Space) :
    ‖fderiv ℝ (phi c θ d) x‖ ≤ 1 + 12 * θ :=
  norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun y =>
    norm_phi_lipschitz c hθ hd y x)

theorem norm_fderiv_phi_sub_le (c : Coeff) (hθ : 0 ≤ θ) (hd : 0 < d) (x y : Space) :
    ‖fderiv ℝ (phi c θ d) x - fderiv ℝ (phi c θ d) y‖ ≤ 12 * θ / d * ‖x-y‖ := by
  rw [fderiv_phi _ _ hd, fderiv_phi _ _ hd, add_sub_add_left_eq_sub,
    ← smul_sub θ (fderiv ℝ (field c) (d⁻¹ • x)) (fderiv ℝ (field c) (d⁻¹ • y)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ]
  refine (mul_le_mul_of_nonneg_left (norm_fderiv_field_sub_le _ _ _) hθ).trans_eq ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  ring

theorem norm_fderiv2_phi_le (c : Coeff) (hθ : 0 ≤ θ) (hd : 0 < d) (x : Space) :
    ‖fderiv ℝ (fderiv ℝ (phi c θ d)) x‖ ≤ 12 * θ / d :=
  norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun y =>
    norm_fderiv_phi_sub_le c hθ hd y x)

theorem norm_comp_phi_error (A : Space →L[ℝ] ℝ) (c : Coeff)
    (hθ : 0 ≤ θ) (hd : 0 < d) (x : Space) :
    ‖A.comp (fderiv ℝ (phi c θ d) x) - A‖ ≤ 12 * θ * ‖A‖ := by
  have h := A.opNorm_comp_le (fderiv ℝ (phi c θ d) x - ContinuousLinearMap.id ℝ Space)
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (norm_fderiv_phi_error c hθ hd x)
    (norm_nonneg _))).trans_eq (mul_comm _ _)

theorem norm_comp_phi_lower (A : Space →L[ℝ] ℝ) (c : Coeff)
    (hθ : 0 ≤ θ) (hd : 0 < d) (x : Space) :
    (1 - 12 * θ) * ‖A‖ ≤ ‖A.comp (fderiv ℝ (phi c θ d) x)‖ := by
  have h := norm_sub_norm_le A (A.comp (fderiv ℝ (phi c θ d) x))
  rw [norm_sub_rev A] at h
  linarith only [h.trans (norm_comp_phi_error A c hθ hd x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
