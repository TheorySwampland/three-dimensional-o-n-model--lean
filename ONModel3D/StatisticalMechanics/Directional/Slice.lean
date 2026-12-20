module

public import ONModel3D.StatisticalMechanics.Directional.Prior
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate a one-site slice of the weight against the restricted sphere
law in ising-ii/random.md, lines 68–73 and 101–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory

variable {N : ℕ+}

theorem continuous_slice {H : SpinConfiguration N → Spin N → ℝ}
    (hh : Continuous (Function.uncurry H)) (E : Set (Spin N)) :
    Continuous (fun τ => ∫ s in E, H τ s ∂sphereLaw N) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := (sphereLaw N).restrict E)
      (f := H) hh isCompact_univ

theorem prior_slice' (U : Finset Site) (σ : SpinConfiguration N)
    {H : SpinConfiguration N → Spin N → ℝ} (hh : Continuous (Function.uncurry H))
    (E : Set (Spin N)) :
    (∫ s in E, prior U σ (fun τ => H τ s) ∂sphereLaw N) =
      prior U σ (fun τ => ∫ s in E, H τ s ∂sphereLaw N) := by
  have hc : Continuous (fun p : Spin N × Pattern N U => H (fillRegion U σ p.2) p.1) :=
    hh.comp (((continuous_fill U σ).comp continuous_snd).prodMk continuous_fst)
  exact integral_integral_swap (f := fun s η => H (fillRegion U σ η) s)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem prior_slice (U : Finset Site) (σ : SpinConfiguration N)
    {H : SpinConfiguration N → Spin N → ℝ} (hh : Continuous (Function.uncurry H))
    {E : Set (Spin N)} (_he : MeasurableSet E) :
    (∫ s in E, prior U σ (fun τ => H τ s) ∂sphereLaw N) =
      prior U σ (fun τ => ∫ s in E, H τ s ∂sphereLaw N) :=
  prior_slice' U σ hh E

end QFTModel.ONModel3D.StatisticalMechanics.Directional
