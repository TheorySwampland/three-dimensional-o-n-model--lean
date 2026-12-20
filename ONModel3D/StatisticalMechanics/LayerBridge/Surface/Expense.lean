module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Exchange
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Jensen
import Mathlib.MeasureTheory.Integral.Prod

/-! Jensen's inequality for the six-panel exchange and the sum of the
individual middle-row charges, os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory

variable {N : ℕ+} {β : ℝ}

private theorem integral_losses (p : Side → Panel) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (hβ : 0 ≤ β) (s : Finset Side) :
    (∫ σ, ∫ τ, losses p hβ s σ τ ∂ν.toMeasure ∂μ.toMeasure) =
      ∑ i ∈ s, charge (p i).k (p i).base hβ (p i).r (p i).t μ ν := by
  have hi (i : Side) : Integrable (Function.uncurry ((p i).loss hβ))
      (μ.toMeasure.prod ν.toMeasure) :=
    ((p i).continuous_loss hβ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs := (continuous_losses p hβ s).integrable_of_hasCompactSupport
    (μ := μ.toMeasure.prod ν.toMeasure) (.of_compactSpace _)
  refine (integral_integral hs).trans ((integral_finsetSum s (fun i _ => hi i)).trans ?_)
  exact Finset.sum_congr rfl fun i _ => integral_prod _ (hi i)

theorem mean_le (p : Side → Panel) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (hβ : 0 ≤ β) {F : SpinConfiguration N → ℝ} (hF : Continuous F)
    (hd : DependsOn F (centersOf p Finset.univ : Set Site))
    (h : (∫ σ, ∫ τ, stage p F hβ Finset.univ σ τ ∂ν.toMeasure ∂μ.toMeasure) ≤
      Real.exp (∑ i, 2 * (p i).expense β) * ∫ τ, Real.exp (F τ) ∂ν.toMeasure) :
    (∫ σ, F σ ∂μ.toMeasure) ≤ Real.log (∫ τ, Real.exp (F τ) ∂ν.toMeasure) +
      ((∑ i, 2 * (p i).expense β) + ∑ i, charge (p i).k (p i).base hβ (p i).r (p i).t μ ν) := by
  have he (σ τ : SpinConfiguration N) : F (patch (centersOf p Finset.univ) σ τ) = F σ :=
    hd fun x hx => ite_eq_left (show x ∈ centersOf p Finset.univ from hx)
  simp only [stage, he] at h
  rw [← integral_losses p μ ν hβ Finset.univ]
  exact jensen_transfer μ ν hF (continuous_losses p hβ Finset.univ) h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
