module

public import ONModel3D.StatisticalMechanics.Window
public import Mathlib.Logic.Function.DependsOn
import ONModel3D.StatisticalMechanics.LayerChain.Entropy

/-! Relative entropy of the window laws and its exponential test bound,
os/vector/surface.md, lines 75–88. Only resampling on the specified
window is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {Λ : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def entropy (β : ℝ) (Λ : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  ∫ σ, Real.log (windowDensity N Λ (β, μ) (fun i => σ i.val)) -
    Real.log (windowDensity N Λ (β, ν) (fun i => σ i.val)) ∂μ.toMeasure

theorem entropy_eq_sub (β : ℝ) (Λ : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    entropy β Λ μ ν =
      (∫ σ, Real.log (windowDensity N Λ (β, μ) (fun i => σ i.val)) ∂μ.toMeasure) -
      ∫ σ, Real.log (windowDensity N Λ (β, ν) (fun i => σ i.val)) ∂μ.toMeasure := by
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Integrable (fun σ => Real.log (windowDensity N Λ (β, ρ) (fun i => σ i.val))) μ.toMeasure :=
    (((windowDensity N Λ (β, ρ)).continuous.log (fun x => (windowDensity_pos β ρ x).ne')).comp
      (continuous_pi fun i => continuous_apply i.val)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  exact integral_sub (hi μ) (hi ν)

theorem integral_le_entropy (hμ : ResamplesWindow β Λ μ) (hν : ResamplesWindow β Λ ν)
    {H : SpinConfiguration N → ℝ} (hc : Continuous H) (hd : DependsOn H (Λ : Set Site))
    {c : ℝ} (he : (∫ σ, Real.exp (H σ) ∂ν.toMeasure) ≤ Real.exp c) :
    (∫ σ, H σ ∂μ.toMeasure) ≤ c + entropy β Λ μ ν := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  let R (σ : SpinConfiguration N) : Pattern N Λ := fun i => σ i.val
  have hr : Continuous R := continuous_pi fun i => continuous_apply i.val
  let T : C(Pattern N Λ, ℝ) := ⟨fun η => H (fillRegion Λ τ η) - c,
    (hc.comp (continuous_fill Λ τ)).sub continuous_const⟩
  have hT (σ : SpinConfiguration N) : T (R σ) = H σ - c := by
    change H (fillRegion Λ τ (R σ)) - c = _
    refine congrArg (· - c) (hd ?_)
    intro i hi
    rw [fillRegion, dite_eq_left (show i ∈ Λ from hi)]
  have hmap (ρ : ProbabilityMeasure (SpinConfiguration N)) {f : Pattern N Λ → ℝ}
      (hf : Continuous f) : (∫ η, f η ∂ρ.toMeasure.map R) = ∫ σ, f (R σ) ∂ρ.toMeasure :=
    integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable
  have hnorm : (∫ η, Real.exp (T η) ∂ν.toMeasure.map R) ≤ 1 := by
    rw [hmap ν T.continuous.rexp]
    simp only [hT, Real.exp_sub, integral_div]
    exact (div_le_one (Real.exp_pos _)).mpr he
  have h := LayerChain.integral_le_log_density (μ.toMeasure.map R) (ν.toMeasure.map R)
    (reference N Λ) (windowDensity N Λ (β, μ)) (windowDensity N Λ (β, ν)) T
    (windowDensity_pos β μ) (windowDensity_pos β ν)
    (fun F => (hmap μ F.continuous).trans (integral_windowDensity hμ F))
    (fun F => (hmap ν F.continuous).trans (integral_windowDensity hν F)) hnorm
  have hl (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Continuous (fun η => Real.log (windowDensity N Λ (β, ρ) η)) :=
    (windowDensity N Λ (β, ρ)).continuous.log fun x => (windowDensity_pos β ρ x).ne'
  rw [hmap μ T.continuous, hmap μ (hl μ), hmap μ (hl ν)] at h
  simp only [hT] at h
  rw [integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
    integral_const, probReal_univ, one_smul] at h
  rw [add_comm, ← sub_le_iff_le_add, entropy_eq_sub]
  exact h

theorem entropy_nonneg (hμ : ResamplesWindow β Λ μ) (hν : ResamplesWindow β Λ ν) :
    0 ≤ entropy β Λ μ ν := by
  simpa using integral_le_entropy hμ hν (H := fun _ => 0) continuous_const
    (fun _ _ _ => rfl) (c := 0) (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
end
