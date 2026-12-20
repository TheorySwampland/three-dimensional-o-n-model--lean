module

public import ONModel3D.StatisticalMechanics.LayerChain.Law
public import ONModel3D.StatisticalMechanics.Prism.Ends
import ONModel3D.StatisticalMechanics.LayerChain.Entropy

/-! Compare the finite trial chain with the actual column marginal,
ising-ii/lateral.md, lines 68–74. Only the trial chain uses the Markov product. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory LayerChain Prism

variable {N : ℕ+} (D : Stack N)

private theorem depends_density (n : ℕ) :
    DependsOn (⇑(D.density n)) (column D.k D.B D.bottom n : Set Site) := by
  intro σ τ he
  refine D.density_congr (fun i hi => ?_)
  exact (depends_rowAt D.k D.B (D.bottom + i)).mono
    (Finset.coe_subset.mpr (level_subset_column D.k D.B D.bottom hi)) he

theorem marginal_log_le (n : ℕ) :
    (∫ σ, Real.log (D.density n σ) ∂D.μ.toMeasure) ≤
      ∫ σ, Real.log (windowDensity N (column D.k D.B D.bottom n) (D.β, D.μ)
        (fun i => σ i.val)) ∂D.μ.toMeasure := by
  let Λ := column D.k D.B D.bottom n
  let R (σ : SpinConfiguration N) : Pattern N Λ := fun i => σ i.val
  have hr : Continuous R := continuous_pi fun i => continuous_apply i.val
  have hmap {f : Pattern N Λ → ℝ} (hf : Continuous f) :
      (∫ η, f η ∂D.μ.toMeasure.map R) = ∫ σ, f (R σ) ∂D.μ.toMeasure :=
    integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure D.ρ.toMeasure
  let H : C(Pattern N Λ, ℝ) :=
    ⟨fun η => Real.log (D.density n (fillRegion Λ τ η)),
      ((D.density n).continuous.comp (continuous_fill Λ τ)).log
        (fun _ => (D.density_pos n _).ne')⟩
  have hH (σ : SpinConfiguration N) : H (R σ) = Real.log (D.density n σ) := by
    refine congrArg Real.log (depends_density D n (x := fillRegion Λ τ (R σ)) ?_)
    intro x hx
    rw [fillRegion, dite_eq_left (show x ∈ Λ from hx)]
  have hn : (∫ η, Real.exp (H η) ∂reference N Λ) ≤ 1 := by
    simp only [H, ContinuousMap.coe_mk, Real.exp_log (D.density_pos n _)]
    exact ((integral_reference D.zero Λ (D.density n) (depends_density D n) τ).symm.trans
      (D.integral_density n)).le
  have h := integral_le_log_density (D.μ.toMeasure.map R) (reference N Λ) (reference N Λ)
    (windowDensity N Λ (D.β, D.μ)) 1 H (windowDensity_pos D.β D.μ) (fun _ => zero_lt_one)
    (fun F => (hmap F.continuous).trans
      (integral_windowDensity (resamplesWindow_of_gibbs D.gibbs Λ) F))
    (fun _ => by simp) hn
  have hc := (windowDensity N Λ (D.β, D.μ)).continuous.log
    (fun x => (windowDensity_pos D.β D.μ x).ne')
  rw [hmap H.continuous, hmap hc] at h
  simpa only [hH, ContinuousMap.one_apply, Real.log_one, integral_zero, sub_zero] using h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
