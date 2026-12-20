module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MixtureLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.PureConditional
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ErgodicBox

/-! Comparing the conditional reading and the cube average in
continuity/quenched.md, lines 80–88. On each ergodic component both
converge in L¹ to the same mean. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  [CompactSpace (Length.Family N β)] {W : Spin N → ℝ}

theorem tendsto_conditional_box (hp : ∀ ν : Length.Family N β, IsPureGibbsState β ν.val)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (hW : Continuous W) :
    Tendsto (fun a => ∫ σ, |conditional β (box a) W σ - boxMean a W σ| ∂μ.toMeasure)
      atTop (𝓝 0) := by
  let w : C(Spin N,ℝ) := ⟨W,hW⟩
  have hw (x) : W x ∈ Set.Icc (-‖w‖) ‖w‖ :=
    abs_le.mp ((Real.norm_eq_abs (W x)) ▸ w.norm_coe_le_norm x)
  have hc (a) : Continuous fun σ => |conditional β (box a) W σ - boxMean a W σ| :=
    ((continuous_conditional β (box a) hW).sub (continuous_boxMean a hW)).abs
  refine tendsto_zero_of_ergodic (B := ‖w‖ + ‖w‖) ht hg hc ?_ ?_
  · intro a σ
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (conditional_mem β (box a) hW hw σ))
      (abs_le.mpr (boxMean_mem_Icc a hw σ)))
  · intro ν
    have hl := (tendsto_abs_conditional_sub (hp ν) hW).add
      (tendsto_boxMean_of_ergodicGibbs ν.property hW)
    rw [add_zero] at hl
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun a => ?_) hl
    let m := ∫ τ, W (τ 0) ∂ν.val.toMeasure
    have h₁ : Integrable (fun σ => |conditional β (box a) W σ - m|) ν.val.toMeasure :=
      ((continuous_conditional β (box a) hW).sub continuous_const).abs.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h₂ : Integrable (fun σ => |boxMean a W σ - m|) ν.val.toMeasure :=
      ((continuous_boxMean a hW).sub continuous_const).abs.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [← integral_add h₁ h₂]
    refine integral_mono ((hc a).integrable_of_hasCompactSupport (.of_compactSpace _))
      (h₁.add h₂) fun σ => ?_
    exact (abs_sub_le _ m _).trans_eq (congrArg (_ + ·) (abs_sub_comm m _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
