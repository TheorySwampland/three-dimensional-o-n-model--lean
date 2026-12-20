module

public import ONModel3D.StatisticalMechanics.LayerBridge.Sum
public import ONModel3D.StatisticalMechanics.LayerBridge.Rim
import Mathlib.Tactic.Ring

/-! The stationary reverse-entropy condition of ising-ii/lateral.md,
lines 34–55. The distance to the common endpoint is r+1. The area
normalization is written explicitly in the smallness condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} {k : Fin 3} {β : ℝ} {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

def reverseEntropy (B : Finset Site) (hβ : 0 ≤ β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (r : ℕ) : ℝ :=
  2 * total B hβ ν r ν + ∫ y, Real.log (windowDensity N B (β,ν) y) *
    windowDensity N B (β,ν) y ∂reference N B

def ReverseRate (k : Fin 3) (hβ : 0 ≤ β) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∀ᶠ L : ℕ in atTop,
    reverseEntropy (face k L) hβ ν r ≤ ε * (face k L).card

variable (D : Stack N) (hβ : 0 ≤ D.β) (r : ℕ)

theorem reverseEntropy_eq :
    reverseEntropy D.B hβ D.μ r = 2 * endpointMean D hβ r D.μ := by
  rw [endpointMean_eq,reverseEntropy]
  change 2 * total D.B hβ D.μ r D.μ + meanLog D D.marginal = _
  ring

theorem endpointMean_nonneg (μ : ProbabilityMeasure (SpinConfiguration N)) :
    0 ≤ endpointMean D hβ r μ :=
  integral_nonneg fun _ => endpoint_nonneg D hβ r _

theorem reverseEntropy_integral :
    reverseEntropy D.B hβ D.μ r =
      ∫ x, (∫ y, (Real.log (D.marginal y) - Real.log (middleDensity D hβ r x y)) *
        D.marginal y ∂reference N D.B) * D.marginal x ∂reference N D.B := by
  rw [reverseEntropy_eq,endpointMean,← integral_const_mul]
  let F := (2:ℝ) • endpoint D hβ r
  have he := integral_windowDensity (resamplesWindow_of_gibbs D.gibbs D.B) F
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [← endpoint_eq]
  rfl

theorem endpointMean_sub (μ : ProbabilityMeasure (SpinConfiguration N)) :
    endpointMean D hβ r μ - endpointMean D hβ r D.μ =
      total D.B hβ D.μ r μ - total D.B hβ D.μ r D.μ := by
  rw [endpointMean_eq,endpointMean_eq,add_sub_add_right_eq_sub]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
