module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Phi
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A parameter integral with compact spin parameter space. The uniform derivative
bound needed for differentiation follows from joint continuity and compactness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak

open MeasureTheory Filter

variable {Ω X : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] [SecondCountableTopology Ω] (ν : Measure Ω) [IsFiniteMeasure ν] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [LocallyCompactSpace X] {f : X → Ω → ℝ} {g : X → Ω → X →L[ℝ] ℝ}

/-- Joint continuity in the parameter and state gives a continuously
differentiable integral. -/
theorem parameter (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ x a, HasFDerivAt (fun u => f u a) (g x a) x) :
    ContDiff ℝ 1 (fun x => ∫ a, f x a ∂ν) ∧
    ∀ x, HasFDerivAt (fun u => ∫ a, f u a ∂ν) (∫ a, g x a ∂ν) x := by
  have he (x : X) (a : Ω) : fderiv ℝ (fun u => f u a) x = g x a := (hd x a).fderiv
  have hj : Continuous fun p : X × Ω => fderiv ℝ (fun u => f u p.2) p.1 := by
    simp only [he]
    exact hg
  have h (x : X) : HasFDerivAt (fun u => ∫ a, f u a ∂ν) (∫ a, g x a ∂ν) x := by
    have h₁ := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := ν) (F := f)
      (x₀ := x) univ_mem isCompact_univ MeasurableSet.univ (measure_ne_top _ _) (Set.Subset.refl _)
      hf.continuousOn (fun a _ u _ => (hd u a).differentiableAt.differentiableWithinAt)
      hj.continuousOn
    simpa only [Measure.restrict_univ, he] using h₁
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (h x).differentiableAt, ?_⟩, h⟩
  rw [show fderiv ℝ (fun u => ∫ a, f u a ∂ν) = fun u => ∫ a, g u a ∂ν from
    funext fun u => (h u).fderiv]
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := ν) (f := g) hg isCompact_univ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak
end
