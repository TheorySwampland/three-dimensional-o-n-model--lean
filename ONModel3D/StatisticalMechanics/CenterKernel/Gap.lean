module

public import ONModel3D.StatisticalMechanics.CenterKernel.Plan
public import ONModel3D.StatisticalMechanics.CenterKernel.Score
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! The posterior mean gap under any coupling of the strip marginals,
center-kernel/latent.md, lines 48–63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {N : ℕ+} {D S : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {π : ProbabilityMeasure (Pattern N S × Pattern N S)} {r : SpinConfiguration N → ℝ}

theorem Plan.gap (hπ : Plan S μ ν π) (ω : SpinConfiguration N) (hr : Posterior D μ ν r)
    (hd : DependsOn r (S : Set Site)) :
    score μ ν r ^ 2 ≤ ∫ z, (r (fillRegion S ω z.1) - r (fillRegion S ω z.2))^2 ∂π.toMeasure := by
  let F (z : Pattern N S × Pattern N S) := r (fillRegion S ω z.1)
  let G (z : Pattern N S × Pattern N S) := r (fillRegion S ω z.2)
  have hc := hr.continuous.comp (continuous_fill S ω)
  have hf : Continuous F := hc.comp continuous_fst
  have hg : Continuous G := hc.comp continuous_snd
  have he : score μ ν r = ∫ z, F z - G z ∂π.toMeasure := by
    rw [hr.score_eq, ← hπ.integral_left ω hr.continuous.measurable hd,
      ← hπ.integral_right ω hr.continuous.measurable hd,
      integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hg.integrable_of_hasCompactSupport (.of_compactSpace _))]
  rw [he]
  have hs : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
  exact hs.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _)
    ((hf.sub hg).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hf.sub hg).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
