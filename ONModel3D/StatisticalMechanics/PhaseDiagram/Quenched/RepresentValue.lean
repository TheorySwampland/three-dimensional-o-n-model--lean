module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MeanSet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.LocalValue

/-! The value of a representative with identical one-site marginal,
continuity/marginal.md, lines 38–59 and continuity/quenched.md, lines
29–33. Only the single-site factors require conditional convergence. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ}

theorem tendsto_log_conditional_of_abs {μ : ProbabilityMeasure (SpinConfiguration N)}
    {W : Spin N → ℝ} {b B : ℝ} (hW : Continuous W) (hb : 0 < b)
    (hWB : ∀ v, W v ∈ Set.Icc b B)
    (hc : Tendsto (fun a => ∫ σ, |conditional β (box a) W σ -
      (∫ τ, W (τ 0) ∂μ.toMeasure)| ∂μ.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun a => ∫ σ, Real.log (conditional β (box a) W σ) ∂μ.toMeasure)
      atTop (𝓝 (Real.log (∫ τ, W (τ 0) ∂μ.toMeasure))) := by
  let m := ∫ τ, W (τ 0) ∂μ.toMeasure
  have hm : b ≤ m := by
    have hi : Integrable (fun τ => W (τ 0)) μ.toMeasure :=
      (hW.comp (continuous_apply 0)).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const b) hi (fun τ => (hWB (τ 0)).1)
  have ht := hc.div_const b
  rw [zero_div] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ ht)
  intro a
  let D := conditional β (box a) W
  have hD : Continuous D := continuous_conditional β (box a) hW
  have hd (σ) : b ≤ D σ := (conditional_mem β (box a) hW hWB σ).1
  have hl := hD.log fun σ => (hb.trans_le (hd σ)).ne'
  have he : (∫ σ, Real.log (D σ) ∂μ.toMeasure) - Real.log m =
      ∫ σ, Real.log (D σ) - Real.log m ∂μ.toMeasure := by
    rw [integral_sub (hl.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), integral_const, probReal_univ, one_smul]
  change ‖(∫ σ, Real.log (D σ) ∂μ.toMeasure) - Real.log m‖ ≤
    (∫ σ, |D σ - m| ∂μ.toMeasure) / b
  rw [he, ← integral_div]
  refine norm_integral_le_of_norm_le
    (((hD.sub continuous_const).abs.div_const b).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_sub_log_le hb (hd σ) hm

theorem Perturbation.tendsto_value_of_representative (P : Perturbation N) (x : ℝ)
    (ν : MeanState N β) (ρ : Length.Family N β)
    (hr : ∀ W : C(Spin N, ℝ), originMean ν.val W = originMean ρ.val W)
    (hc : ∀ W : Spin N → ℝ, Continuous W →
      Tendsto (fun a => ∫ σ, |conditional β (box a) W σ -
        (∫ τ, W (τ 0) ∂ν.val.toMeasure)| ∂ν.val.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun a => P.localValue β x (box a) ν.val) atTop (𝓝 (P.value x ρ)) := by
  have he (W : Spin N → ℝ) (hW : Continuous W) :
      (∫ σ, W (σ 0) ∂ν.val.toMeasure) = ∫ σ, W (σ 0) ∂ρ.val.toMeasure := hr ⟨W,hW⟩
  obtain ⟨B,_,_,hm⟩ := P.exists_bounds x
  simp_rw [P.localValue_apply, he _ (P.continuous_linear x), P.integral_linear, P.value_apply]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => ?_)
  have hF := P.continuous_factor (some j)
  have ht := tendsto_log_conditional_of_abs hF (Real.exp_pos (-B)) (P.factor_mem hm (some j))
    (hc _ hF)
  rw [he _ hF] at ht
  exact ht.const_mul _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
