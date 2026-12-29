module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

import Mathlib.Tactic.Ring

/-! Unit-bounded pairings are continuous in the two L¹ inputs,
including after conditioning on a fixed sigma algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem unit_integrable {F : Ω → ℝ} (hF : AEStronglyMeasurable F μ)
    (hb : ∀ᵐ ω ∂μ, |F ω| ≤ 1) : Integrable F μ :=
  .of_bound hF 1 (by simpa only [Real.norm_eq_abs] using hb)

theorem pairing_limit {A B : ℕ → Ω → ℝ} {F G : Ω → ℝ}
    (hA : ∀ n, AEStronglyMeasurable (A n) μ) (hB : ∀ n, AEStronglyMeasurable (B n) μ)
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    (ha : ∀ n, ∀ᵐ ω ∂μ, |A n ω| ≤ 1) (hb : ∀ n, ∀ᵐ ω ∂μ, |B n ω| ≤ 1)
    (hf : ∀ᵐ ω ∂μ, |F ω| ≤ 1) (hg : ∀ᵐ ω ∂μ, |G ω| ≤ 1)
    (hAn : Tendsto (fun n => ∫ ω, |A n ω - F ω| ∂μ) atTop (𝓝 0))
    (hBn : Tendsto (fun n => ∫ ω, |B n ω - G ω| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, A n ω * B n ω ∂μ) atTop (𝓝 (∫ ω, F ω * G ω ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hAn.add hBn)
  have hAi := unit_integrable (hA n) (ha n)
  have hBi := unit_integrable (hB n) (hb n)
  have hFi := unit_integrable hF hf
  have hGi := unit_integrable hG hg
  have hAB : Integrable (fun ω => A n ω * B n ω) μ :=
    hAi.mul_bdd (hB n) (by simpa only [Real.norm_eq_abs] using hb n)
  have hFG : Integrable (fun ω => F ω * G ω) μ :=
    hFi.mul_bdd hG (by simpa only [Real.norm_eq_abs] using hg)
  rw [← integral_sub hAB hFG]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi₁ : Integrable (fun ω => |A n ω-F ω|) μ := (hAi.sub hFi).abs
  have hi₂ : Integrable (fun ω => |B n ω-G ω|) μ := (hBi.sub hGi).abs
  rw [← integral_add hi₁ hi₂]
  refine integral_mono_of_nonneg (.of_forall fun ω => norm_nonneg _)
    (hi₁.add hi₂) ?_
  filter_upwards [hb n,hf] with ω hbω hfω
  rw [Real.norm_eq_abs,
    show A n ω*B n ω - F ω*G ω = (A n ω-F ω)*B n ω + F ω*(B n ω-G ω) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hbω)
    (mul_le_of_le_one_left (abs_nonneg _) hfω)

theorem conditional_pairing_limit (Z : MeasurableSpace Ω) {A B : ℕ → Ω → ℝ} {F G : Ω → ℝ}
    (hA : ∀ n, AEStronglyMeasurable[m] (A n) μ) (hB : ∀ n, AEStronglyMeasurable[m] (B n) μ)
    (hF : AEStronglyMeasurable[m] F μ) (hG : AEStronglyMeasurable[m] G μ)
    (ha : ∀ n, ∀ᵐ ω ∂μ, |A n ω| ≤ 1) (hb : ∀ n, ∀ᵐ ω ∂μ, |B n ω| ≤ 1)
    (hf : ∀ᵐ ω ∂μ, |F ω| ≤ 1) (hg : ∀ᵐ ω ∂μ, |G ω| ≤ 1)
    (hAn : Tendsto (fun n => ∫ ω, |A n ω - F ω| ∂μ) atTop (𝓝 0))
    (hBn : Tendsto (fun n => ∫ ω, |B n ω - G ω| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, μ[A n | Z] ω * μ[B n | Z] ω ∂μ) atTop
      (𝓝 (∫ ω, μ[F | Z] ω * μ[G | Z] ω ∂μ)) := by
  have hcon {C : ℕ → Ω → ℝ} {H : Ω → ℝ} (hC : ∀ n, Integrable (C n) μ)
      (hH : Integrable H μ) (ht : Tendsto (fun n => ∫ ω, |C n ω-H ω| ∂μ) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ ω, |μ[C n | Z] ω-μ[H | Z] ω| ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) ht
    calc
      _ = ∫ ω, |μ[C n-H | Z] ω| ∂μ := by
        apply integral_congr_ae
        filter_upwards [condExp_sub (hC n) hH Z] with ω he
        rw [he,Pi.sub_apply]
      _ ≤ _ := integral_abs_condExp_le (m := Z) (C n-H)
  exact pairing_limit (fun _ => integrable_condExp.aestronglyMeasurable)
    (fun _ => integrable_condExp.aestronglyMeasurable)
    integrable_condExp.aestronglyMeasurable integrable_condExp.aestronglyMeasurable
    (fun n => ae_bdd_abs_condExp_of_ae_bdd_abs (ha n)) (fun n => ae_bdd_abs_condExp_of_ae_bdd_abs (hb n))
    (ae_bdd_abs_condExp_of_ae_bdd_abs hf) (ae_bdd_abs_condExp_of_ae_bdd_abs hg)
    (hcon (fun n => unit_integrable (hA n) (ha n)) (unit_integrable hF hf) hAn)
    (hcon (fun n => unit_integrable (hB n) (hb n)) (unit_integrable hG hg) hBn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror
end
