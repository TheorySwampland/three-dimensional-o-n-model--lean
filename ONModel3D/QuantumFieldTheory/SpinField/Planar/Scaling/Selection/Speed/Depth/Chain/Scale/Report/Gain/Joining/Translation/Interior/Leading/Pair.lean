module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Shift

/-! A continuous family of observations sees only the first reverse coefficient in the limit, uniformly in the bounded input sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading

open Finset Filter Metric
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {C H s t : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

variable {u : ℝ → ℕ → E} {L : ℝ → E →L[ℝ] ℝ}

theorem tends (hc : 0 ≤ C) (hh : 0 ≤ H)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, ‖u t j‖ ≤ C*H^j) (hL : ContinuousAt L 0)
    (m : ℕ) :
    Tendsto (fun t => L t (peel (u t) m t) - L 0 (u t m)) (𝓝 0) (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
  have h₂ : Tendsto (fun t => ‖L t - L 0‖) (𝓝 0) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hL.tendsto.sub_const (L 0)).norm
  have hb : Tendsto (fun t : ℝ => ‖L t - L 0‖ * (C*H^m) +
      ‖t‖ * (‖L t‖ * (C*H^(m+1)*2))) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul,add_zero] using
      (h₂.mul_const (C*H^m)).add (h₁.mul (hL.tendsto.norm.mul_const (C*H^(m+1)*2)))
  have hx : ∀ᶠ t : ℝ in 𝓝 0, H*|t| ≤ 1/2 := by
    have h : Tendsto (fun t : ℝ => H * ‖t‖) (𝓝 0) (𝓝 0) := by
      simpa using h₁.const_mul H
    simpa only [Real.norm_eq_abs] using h.eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_ hb
  filter_upwards [hu,hx] with t ht hh'
  rw [first hc hh ht hh',map_add,map_smul,add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((L t-L 0).le_opNorm _).trans (mul_le_mul_of_nonneg_left (ht m) (norm_nonneg _))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (((L t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (summable hc hh ht hh' (m+1)).2 (norm_nonneg _))) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading
end
