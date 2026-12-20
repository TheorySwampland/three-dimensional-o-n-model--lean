module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MeanSet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Reverse
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.PermuteTail
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Parity
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.EvenTail

/-! Single-site conditional means on mean-state components in
continuity/marginal.md, lines 38–42. The even-cube mean determines the
tail projection, and reverse convergence recovers the finite conditional means. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory QuantumFieldTheory.SpinField.Critical.Tail
open scoped Topology

variable {N : ℕ+} {β : ℝ} {W : Spin N → ℝ}

private theorem tendsto_abs_triangle {μ : ProbabilityMeasure (SpinConfiguration N)}
    {F G H : ℕ → SpinConfiguration N → ℝ}
    (hf : ∀ a, Continuous (F a)) (hg : ∀ a, Continuous (G a)) (hh : ∀ a, Continuous (H a))
    (hfg : Tendsto (fun a => ∫ σ, |F a σ - G a σ| ∂μ.toMeasure) atTop (𝓝 0))
    (hgh : Tendsto (fun a => ∫ σ, |G a σ - H a σ| ∂μ.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun a => ∫ σ, |F a σ - H a σ| ∂μ.toMeasure) atTop (𝓝 0) := by
  have hl := hfg.add hgh
  rw [add_zero] at hl
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun a => ?_) hl
  have hi {f g : SpinConfiguration N → ℝ} (h₁ : Continuous f) (h₂ : Continuous g) :
      Integrable (fun σ => |f σ - g σ|) μ.toMeasure :=
    (h₁.sub h₂).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_add (hi (hf a) (hg a)) (hi (hg a) (hh a))]
  exact integral_mono (hi (hf a) (hh a)) ((hi (hf a) (hg a)).add (hi (hg a) (hh a)))
    (fun σ => abs_sub_le _ (G a σ) _)

theorem tail_eq_of_meanState (hβ : 0 < β) (ν : MeanState N β) (hW : Continuous W) :
    Joining.P ν.val ⟨fun σ => W (σ 0), hW.comp (continuous_apply 0)⟩ =ᵐ[ν.val.toMeasure]
      fun _ => ∫ τ, W (τ 0) ∂ν.val.toMeasure := by
  obtain ⟨ht, hg, hm⟩ := ν.property
  refine tail_eq_of_even_mean ht hW (two_step_all hβ ht hg _) ?_
  exact tendsto_abs_triangle (fun a => continuous_blockReading (evenCube a) hW)
    (fun a => continuous_boxMean a hW) (fun _ => continuous_const)
    (tendsto_even_cube hβ ht hg hW) (hm ⟨W, hW⟩)

theorem tendsto_conditional_of_meanState (hβ : 0 < β) (ν : MeanState N β) (hW : Continuous W) :
    Tendsto (fun a => ∫ σ, |conditional β (box a) W σ - (∫ τ, W (τ 0) ∂ν.val.toMeasure)|
      ∂ν.val.toMeasure) atTop (𝓝 0) :=
  tendsto_conditional_of_tail ν.property.2.1 hW (tail_eq_of_meanState hβ ν hW)

theorem tendsto_conditional_box_of_meanState (hβ : 0 < β) (ν : MeanState N β)
    (hW : Continuous W) :
    Tendsto (fun a => ∫ σ, |conditional β (box a) W σ - boxMean a W σ| ∂ν.val.toMeasure)
      atTop (𝓝 0) := by
  refine tendsto_abs_triangle (fun a => continuous_conditional β (box a) hW)
    (fun _ => continuous_const) (fun a => continuous_boxMean a hW)
    (tendsto_conditional_of_meanState hβ ν hW) ?_
  simp_rw [abs_sub_comm _ (boxMean _ W _)]
  exact ν.property.2.2 ⟨W, hW⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
