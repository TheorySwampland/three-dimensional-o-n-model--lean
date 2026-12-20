module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.LocalLimit
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffered

/-! A fixed tangential average requires the Gibbs kernels only on a finite
neighborhood, os/vector/surface.md, lines 3–10 and 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory LayerChain

variable {N : ℕ+} {β : ℝ}

theorem fixed_region (k : Fin 3) (b : ℕ)
    {F : ProbabilityMeasure (SpinConfiguration N) → ProbabilityMeasure (SpinConfiguration N) → ℝ}
    (hf : Continuous (Function.uncurry F)) (z : ℝ) {c d : ℝ}
    (h : ∀ μ ν : State N β,
      |(∑ y ∈ face k b, F (translate y μ.val) (translate y ν.val)) /
        ((face k b).card : ℝ) - z| ≤ c) (hd : c < d) :
    ∃ w : ℕ, ∀ μ ν, InRegion β (box w) μ → InRegion β (box w) ν →
      |(∑ y ∈ face k b, F (translate y μ) (translate y ν)) / ((face k b).card : ℝ) - z| ≤ d := by
  let G (μ ν : ProbabilityMeasure (SpinConfiguration N)) :=
    |(∑ y ∈ face k b, F (translate y μ) (translate y ν)) / ((face k b).card : ℝ) - z|
  have hg : Continuous (Function.uncurry G) := by
    have hs : Continuous (fun p : ProbabilityMeasure (SpinConfiguration N) ×
        ProbabilityMeasure (SpinConfiguration N) =>
          ∑ y ∈ face k b, F (translate y p.1) (translate y p.2)) :=
      continuous_finsetSum _ fun y _ => hf.comp (((continuous_translate y).comp continuous_fst).prodMk
        ((continuous_translate y).comp continuous_snd))
    exact ((hs.div_const _).sub continuous_const).abs
  exact (eventually_region (β := β) hg (fun μ ν hμ hν => h ⟨μ,hμ⟩ ⟨ν,hν⟩) hd).exists

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
