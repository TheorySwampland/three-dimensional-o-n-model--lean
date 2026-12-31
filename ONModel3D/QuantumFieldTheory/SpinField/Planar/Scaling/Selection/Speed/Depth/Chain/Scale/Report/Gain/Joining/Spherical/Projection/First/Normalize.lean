module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Normalize the restricted magnetic evolution by the external
source power. The scalar normalizes the inverse cost and the
transverse estimate in opposite directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace First

variable {V E U Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

def normalize (L : E ≃L[ℝ] E) (t : ℝ) (ht : 0 < t) : E ≃L[ℝ] E where
  toFun y := t • L y
  invFun x := t⁻¹ • L.symm x
  map_add' x y := by rw [map_add,smul_add]
  map_smul' a x := by rw [map_smul,smul_comm]; rfl
  left_inv x := by dsimp only; rw [map_smul,L.symm_apply_apply,inv_smul_smul₀ ht.ne']
  right_inv y := by dsimp only; rw [map_smul,L.apply_symm_apply,smul_inv_smul₀ ht.ne']
  continuous_toFun := continuous_const.smul L.continuous
  continuous_invFun := continuous_const.smul L.symm.continuous

theorem normalize_bound {L : E ≃L[ℝ] E} {t B D : ℝ} (ht : 0 < t)
    (he : B ≤ t*D) (hL : ‖L.symm.toContinuousLinearMap‖ ≤ B) (x : E) :
    ‖(normalize L t ht).symm x‖ ≤ D*‖x‖ := by
  change ‖t⁻¹ • L.symm x‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_le_iff₀ ht,← mul_assoc]
  exact (L.symm.toContinuousLinearMap.le_of_opNorm_le hL x).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem inverse_power {t b Δ : ℝ} (hb : 0 < b)
    (he : 1/2 ≤ t*b^(3-Δ)) : b^Δ ≤ t*(2*b^3) := by
  rw [Real.rpow_sub hb,← mul_div_assoc,le_div_iff₀ (by positivity)] at he
  rw [show b^(3:ℝ) = b^3 by simpa only [Nat.cast_ofNat] using Real.rpow_natCast b 3] at he
  linarith only [he]

theorem transverse_power {t b Δ γ : ℝ} (hb : 0 < b)
    (he : t*b^(3-Δ) ≤ 2) : t*b^(-γ) ≤ 2*b^(-(3+γ-Δ)) := by
  have h := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hb.le (-(3+γ-Δ)))
  rw [mul_assoc,← Real.rpow_add hb,show 3-Δ + -(3+γ-Δ) = -γ by ring] at h
  exact h

theorem factor {b Δ : ℝ} (hb : 0 < b) :
    ∀ᶠ d : ℝ in 𝓝 (3-Δ), b^(-d) * b^(3-Δ) ∈ Set.Icc (1/2 : ℝ) 2 := by
  have h : Tendsto (fun d : ℝ => b^(-d) * b^(3-Δ)) (𝓝 (3-Δ)) (𝓝 1) := by
    have hc : Continuous (fun d : ℝ => b^(-d) * b^(3-Δ)) := by fun_prop (disch := positivity)
    have ht := hc.tendsto (3-Δ)
    rw [← Real.rpow_add hb,neg_add_cancel,Real.rpow_zero] at ht
    exact ht
  exact h.eventually (Icc_mem_nhds (by norm_num) (by norm_num))

end First

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
