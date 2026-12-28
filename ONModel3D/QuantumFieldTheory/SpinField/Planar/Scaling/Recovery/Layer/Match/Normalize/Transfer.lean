module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Regularization

/-! Matching a staircase to a continuous readout. A common
multiplicative change of units is absorbed into the amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize

open MeasureTheory
open UniqueCFT.Report (Law)
open Draw (Stable variation variation_triangle norm_sub_le_sum)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
  {T : (I → ℝ) → Law A} {G : (Slot I J → ℝ) → Law A}
  {X Y : Ω → Slot I J → ℝ} {π : State}
  {K L hi c s ξ η : ℝ}

theorem transfer (hT : Stable T K) (hG : Stable G L)
    (hc : 0 ≤ c) (hh : c ≤ hi) (hx : Continuous X) (hy : Continuous Y)
    (h₀ : (∫ σ, variation (G ((c*s) • X σ)) (T (main (X σ))) ∂π.toMeasure) ≤ η)
    (h₁ : ∀ d, (∫ σ, |Y σ d - s*X σ d| ∂π.toMeasure) ≤ ξ) :
    (∫ σ, variation (G (c • Y σ)) (T (main (X σ))) ∂π.toMeasure) ≤
      L * hi * (Fintype.card (Slot I J) * ξ) + η := by
  have hh' := hc.trans hh
  have hm : Continuous fun σ => main (X σ) :=
    continuous_pi fun _ => (continuous_apply _).comp hx
  have h (Z : Ω → Slot I J → ℝ) (hz : Continuous Z) :
      Integrable (fun σ => variation (G (Z σ)) (T (main (X σ)))) π.toMeasure :=
    (continuous_finsetSum _ fun a _ => (((hG.continuous a).comp hz).sub
      ((hT.continuous a).comp hm)).abs).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' := h _ (hx.const_smul (c*s))
  have hu (d : Slot I J) (_ : d ∈ Finset.univ) :
      Integrable (fun σ => |Y σ d - s * X σ d|) π.toMeasure :=
    ((((continuous_apply d).comp hy).sub (continuous_const.mul
      ((continuous_apply d).comp hx))).abs).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hv := (integrable_finsetSum _ hu).const_mul (L*hi)
  refine (integral_mono (h _ (hy.const_smul c)) (hv.add hi') ?_).trans ?_
  · intro σ
    refine (variation_triangle _ (G ((c*s) • X σ)) _).trans (add_le_add ?_ le_rfl)
    refine (hG.bound ..).trans ?_
    change L * ‖(c*s) • X σ - c • Y σ‖ ≤ L * hi * ∑ d, |Y σ d - s * X σ d|
    rw [mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hh (norm_sub_le_sum (Y σ) (s • X σ)) (norm_nonneg _) hh') hG.nonneg
  rw [integral_add' hv hi',integral_const_mul,integral_finsetSum _ hu]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hG.nonneg hh')) h₀
  exact (Finset.sum_le_card_nsmul _ _ ξ (fun d _ => h₁ d)).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize
