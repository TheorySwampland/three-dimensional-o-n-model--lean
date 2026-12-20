module

public import ONModel3D.StatisticalMechanics.CenterKernel.Projection
public import ONModel3D.StatisticalMechanics.CenterKernel.Normalize

/-! The mean Gaussian prediction error is bounded by the increase in
posterior score, center-kernel/latent.md, lines 11–27. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ+} {D B : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {r s : SpinConfiguration N → ℝ} {H : SpinConfiguration N → E} {R : Predictor E}

theorem Predicts.increment (h : Predicts D μ ν H R)
    (hH : Continuous H) (hd : DependsOn H (B : Set Site))
    (hr : Posterior D μ ν r) (hs : Posterior B μ ν s) (hb : D ⊆ B) :
    (∫ σ, R.error (H σ) (r σ) ∂mass μ ν) ≤ score μ ν s - score μ ν r := by
  have hc : Continuous (fun σ => (s σ - r σ)^2) := (hs.continuous.sub hr.continuous).pow 2
  obtain ⟨hi, he⟩ := integrate_weight (mass μ ν) hH hc
  rw [R.exchange (mass μ ν) hH hr.continuous hr.bound, ← hr.increment hs hb, ← he]
  exact integral_mono (R.integrable_reverse (mass μ ν) hH hr.continuous hr.bound) hi
    (h.step hH hd hr hs hb)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
