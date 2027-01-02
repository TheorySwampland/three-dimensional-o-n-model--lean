module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Bound

/-! Only singleton supports can contribute to the occupied part of the first variation. The bound for the generated trial can depend on the finite region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading

open Finset Filter Metric
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {C H s t : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

theorem higher {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 0)
    {f : ℝ → ℂ} {p : ℂ → ℂ} (hm : 1 < m)
    (hf : ∀ᶠ t : ℝ in l, ‖f t‖ ≤ C)
    (hp : ∀ᶠ t : ℝ in l, ‖p t‖ ≤ H*‖t‖^m) :
    Tendsto (fun t : ℝ => ((t:ℂ)^m * f t - p t) / t) l (𝓝 0) := by
  have hz : Tendsto (fun t : ℝ => (C+H) * ‖t‖^(m-1)) l (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by omega : m-1 ≠ 0),mul_zero] using
      (((continuous_norm.tendsto (0:ℝ)).pow (m-1)).const_mul (C+H)).mono_left
        (hl.trans nhdsWithin_le_nhds)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [hf,hp,(show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).filter_mono hl]
    with t hf' hp' ht
  rw [norm_div,Complex.norm_real,div_le_iff₀ (norm_pos_iff.mpr ht),mul_assoc,← pow_succ,
    Nat.sub_add_cancel hm.le,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hp')
  rw [norm_mul,norm_pow,Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right hf' (pow_nonneg (norm_nonneg _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading
end
