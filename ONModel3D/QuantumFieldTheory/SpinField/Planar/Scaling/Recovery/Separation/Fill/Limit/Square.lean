module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Tactic.Linarith

/-! The square of each conditional prediction is dominated by a
conditional second moment. This gives uniform integrability of the
squared errors without any boundedness hypothesis on the target. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill.Limit

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} {w : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : ℕ → MeasurableSpace Ω} {F : Ω → ℝ}

theorem square (hl : ∀ n, u n ≤ m) (hF : MemLp F 2 μ) {Z : Ω → ℝ} (hz : MemLp Z 2 μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => (μ[F | u n]) x) atTop (𝓝 (Z x))) :
    Tendsto (fun n => ∫ x, (Z x - (μ[F | u n]) x)^2 ∂μ) atTop (𝓝 0) := by
  let R (n : ℕ) (x : Ω) := (Z x - (μ[F | u n]) x)^2
  have hi (n) : Integrable (R n) μ := (hz.sub (hF.condExp one_le_two)).integrable_sq
  have hm (n) := (hi n).aestronglyMeasurable
  have hf : Integrable (fun x => ‖F x‖ ^ (2:ℝ)) μ := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hF.integrable_sq
  have h₁ := (hf.uniformIntegrable_condExp hl).unifIntegrable
  have h₂ := unifIntegrable_const (ι := ℕ) le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hz.integrable_sq)
  have hu : UnifIntegrable R 1 μ := by
    refine ((h₂.add h₂).add (h₁.add h₁)).ae_mono hm fun n => ?_
    filter_upwards [Integrable.norm_condExp_rpow_le (m := u n) (f := F) one_le_two hf] with x hx
    simp only [Pi.add_apply,R,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg (Z x - _))]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
    simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hx ⊢
    linarith only [hx,sq_nonneg (Z x + (μ[F | u n]) x)]
  have he : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ht] with x hx
    simpa only [R,sub_self,zero_pow (by decide : 2 ≠ 0)] using
      ((tendsto_const_nhds (x := Z x)).sub hx).pow 2
  have hv := tendsto_Lp_finite_of_tendsto_ae (g := fun _ => (0:ℝ))
    le_rfl ENNReal.one_ne_top hm (memLp_one_iff_integrable.mpr (integrable_const _)) hu he
  simpa only [integral_zero] using
    (tendsto_integral_of_L1' (fun _ => (0:ℝ)) (.of_forall hi) hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill.Limit
