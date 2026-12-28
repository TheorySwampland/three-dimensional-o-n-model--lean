module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber
import Mathlib.Analysis.SpecificLimits.Basic

/-! A backward radial trajectory of growth exp(dj) has no component
above energy d. We use the compact spectral theorem only in the
physical reflection space, without assuming magnetic completeness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Selection.Threshold Filter
open scoped InnerProductSpace Topology

variable {P : Fiber} {d μ : ℝ} {x : ℕ → P.E} {z : P.E}

structure History (P : Fiber) (d : ℝ) (x : ℕ → P.E) : Prop where
  nested : ∀ i, P.heat (x (i+1)) = x i
  growth : ∃ B > (0:ℝ), ∀ i, ‖x i‖ ≤ B * (Real.exp d)^i

theorem History.vanishes (hx : History P d x) (h0 : x 0 = 0) : ∀ i, x i = 0 := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    have he : ⟪P.heat (x (i+1)),x (i+2)⟫_ℝ = ⟪x (i+1),P.heat (x (i+2))⟫_ℝ :=
      P.symmetric _ _
    rw [hx.nested,hx.nested,ih,inner_zero_left] at he
    exact inner_self_eq_zero.mp he.symm

private theorem History.pair (hx : History P d x)
    (hz : z ∈ Module.End.eigenspace P.heat.toLinearMap μ) (i : ℕ) :
    ⟪z,x 0⟫_ℝ = μ^i * ⟪z,x i⟫_ℝ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : P.heat z = μ • z := Module.End.mem_eigenspace_iff.mp hz
    have he : ⟪P.heat z,x (i+1)⟫_ℝ = ⟪z,P.heat (x (i+1))⟫_ℝ :=
      P.symmetric _ _
    rw [h,hx.nested,real_inner_smul_left] at he
    rw [ih,← he,pow_succ,mul_assoc]

theorem History.high (hx : History P d x)
    (hpos : ∀ y, 0 ≤ ⟪y,P.heat y⟫_ℝ)
    (hz : z ∈ Module.End.eigenspace P.heat.toLinearMap μ)
    (hμ : μ < Real.exp (-d)) : ⟪z,x 0⟫_ℝ = 0 := by
  by_cases h0 : z = 0
  · rw [h0,inner_zero_left]
  have h : P.heat z = μ • z := Module.End.mem_eigenspace_iff.mp hz
  have hp := hpos z
  rw [h,real_inner_smul_right,real_inner_self_eq_norm_sq] at hp
  have hμ' := nonneg_of_mul_nonneg_left hp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0))
  have hs : μ * Real.exp d < 1 := by
    refine (mul_lt_mul_of_pos_right hμ (Real.exp_pos d)).trans_eq ?_
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  obtain ⟨B,hB,hg⟩ := hx.growth
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hμ'
    (Real.exp_pos d).le) hs).mul_const (‖z‖ * B)
  rw [zero_mul] at ht
  refine abs_nonpos_iff.mp (ge_of_tendsto' ht fun i => ?_)
  rw [hx.pair hz i,abs_mul,abs_of_nonneg (pow_nonneg hμ' _)]
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hg i) (norm_nonneg _))) (pow_nonneg hμ' i)).trans_eq ?_
  rw [mul_pow]
  ring

private theorem eigen_orthogonal (hμ : μ < Real.exp (-d))
    (hz : z ∈ Module.End.eigenspace P.heat.toLinearMap μ) :
    z ∈ (band P.heat d)ᗮ := by
  rw [band,← Submodule.iInf_orthogonal]
  refine (Submodule.mem_iInf _).mpr fun t y hy => ?_
  have hlt := hμ.trans_le (Real.exp_le_exp.mpr (neg_le_neg t.property))
  exact P.symmetric.orthogonalFamily_eigenspaces.pairwise hlt.ne hz y hy

theorem History.low [CompleteSpace P.E] (hx : History P d x)
    (hc : IsCompactOperator P.heat) (hpos : ∀ y, 0 ≤ ⟪y,P.heat y⟫_ℝ) :
    x 0 ∈ band P.heat d := by
  obtain ⟨y,hy,w,hw,he⟩ := (band P.heat d).exists_add_mem_mem_orthogonal (x 0)
  have hzero : w ∈ (⨆ μ : ℝ, Module.End.eigenspace P.heat.toLinearMap μ)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun μ z hz => ?_
    rcases lt_or_ge μ (Real.exp (-d)) with hμ | hμ
    · have h₁ := hx.high hpos hz hμ
      have h₂ := eigen_orthogonal hμ hz y hy
      rw [real_inner_comm] at h₂
      rwa [he,inner_add_right,h₂,zero_add] at h₁
    · have hp := (Real.exp_pos _).trans_le hμ
      have ht : -Real.log μ ≤ d :=
        neg_le.mp ((Real.le_log_iff_exp_le hp).mpr hμ)
      apply hw z
      refine level_le_band ht ?_
      rw [level,neg_neg,Real.exp_log hp]
      exact hz
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc P.symmetric,
    Submodule.mem_bot] at hzero
  rw [he,hzero,add_zero]
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
