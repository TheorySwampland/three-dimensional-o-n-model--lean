module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.LocalValue
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ConditionalBox
public import Mathlib.Order.Filter.Curry

/-! Iterated limits of continuous local readings in continuity/quenched.md,
lines 80–95. The index in the second argument is sent to infinity first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

variable {N : ℕ+} {ι : Type*} {l : Filter ι} {z : ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ι → ProbabilityMeasure (SpinConfiguration N)}

theorem tendsto_iterated {f : ℕ → ι → ℝ} {g : ℕ → ℝ}
    (hi : ∀ a, Tendsto (f a) l (𝓝 (g a))) (ha : Tendsto g atTop (𝓝 z)) :
    Tendsto (fun p : ℕ × ι => f p.1 p.2) (Filter.curry atTop l) (𝓝 z) := by
  have h₀ : Tendsto (fun p : ℕ × ι => f p.1 p.2 - g p.1) (Filter.curry atTop l) (𝓝 0) := by
    refine Tendsto.curry (f := fun a i => f a i - g a) (Eventually.of_forall fun a => ?_)
    simpa only [sub_self] using (hi a).sub_const (g a)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    h₀.add (ha.comp (tendsto_fst.mono_left (curry_le_prod (m := l))))

theorem tendsto_integral_iterated (hu : Tendsto ρ l (𝓝 μ))
    {F : ℕ → SpinConfiguration N → ℝ} (hc : ∀ a, Continuous (F a))
    (ht : Tendsto (fun a => ∫ σ, F a σ ∂μ.toMeasure) atTop (𝓝 z)) :
    Tendsto (fun p : ℕ × ι => ∫ σ, F p.1 σ ∂(ρ p.2).toMeasure)
      (Filter.curry atTop l) (𝓝 z) :=
  tendsto_iterated (f := fun a i => ∫ σ, F a σ ∂(ρ i).toMeasure)
    (fun a => ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F a,hc a⟩ : C(SpinConfiguration N,ℝ))).tendsto μ).comp hu) ht

theorem tendsto_conditional_box_iterated {β : ℝ} [CompactSpace (Length.Family N β)]
    (hp : ∀ ν : Length.Family N β, IsPureGibbsState β ν.val)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hu : Tendsto ρ l (𝓝 μ)) {W : Spin N → ℝ} (hW : Continuous W) :
    Tendsto (fun p : ℕ × ι =>
      ∫ σ, |conditional β (box p.1) W σ - boxMean p.1 W σ| ∂(ρ p.2).toMeasure)
        (Filter.curry atTop l) (𝓝 0) :=
  tendsto_integral_iterated hu (F := fun a σ => |conditional β (box a) W σ - boxMean a W σ|)
    (fun a => ((continuous_conditional β (box a) hW).sub (continuous_boxMean a hW)).abs)
    (tendsto_conditional_box hp ht hg hW)

theorem eventually_of_curry {p : ι → Prop}
    (h : ∀ᶠ z : ℕ × ι in Filter.curry atTop l, p z.2) : ∀ᶠ i in l, p i :=
  (eventually_curry_iff.mp h).exists.choose_spec

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
