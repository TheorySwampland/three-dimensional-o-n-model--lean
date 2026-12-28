module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Comparison

/-! The chart inverse is fixed on the whole mesh. Only the comparison
paths and their constants can vary along different sequences of visits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory UniqueCFT.Rigidity
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {β s₀ ℓ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {f : F → F} {x : ℕ → E}
    {J : F ≃L[ℝ] E} {ψ : E → F}

/-- Pair the analytic force in the chart with the actual column step
in the original coordinates, using the same inverse at both endpoints. -/
theorem HasChart.of_comparison
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hψ : HasStrictFDerivAt ψ (J.symm : E →L[ℝ] F) 0) (hz : ψ 0 = 0)
    (hstep : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      Path.Motion (map σ atTop) x (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ) ∧
      Path.Comparison (map σ atTop) x (Speed.cost H β s₀ ℓ) (fun z => J (f (ψ z)))) :
    HasChart ν S p Q := by
  refine ⟨s₀, ℓ, β, H, hs, hℓ, hβ, hH, hv, F, inferInstance, inferInstance, inferInstance,
    G, f, ψ ∘ x, h, hf, ?_⟩
  intro σ hσ hlim
  obtain ⟨hm, hp⟩ := hstep σ hσ hlim
  have hc : ContinuousAt (fun z => J (f (ψ z))) 0 :=
    J.continuous.continuousAt.comp (hf.continuousAt.comp_of_eq hψ.continuousAt hz)
  have hw := (hH.tendsto_cost s₀ hℓ hβ).mono_left hσ
  obtain ⟨c, hc', b, hb, hd⟩ := hp.drift hm hc (by rw [hz, h.vanishes, map_zero]) hw
    (Eventually.of_forall (hH.cost_nonneg β s₀))
  obtain ⟨c', hc'', b', _, hd'⟩ := hd.chart (f' := f) hc' hb hψ hz
    (Eventually.of_forall fun i => J.symm_apply_apply (f (ψ (x i))))
  exact ⟨c', hc'', b', hd'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
