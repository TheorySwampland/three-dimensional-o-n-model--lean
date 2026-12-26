module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Amplitude
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Error
import Mathlib.Tactic

/-! Cumulative angular pressure balance on the second half of the mesh.
The index at which the estimate starts is independent of the chosen law,
provided the comparison constant is uniform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Filter
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (a : E → ℝ) {b K R A B t D ε : ℝ}

theorem bound (w : Difference.Window b K R) (ht : 0 < t) (hy : t * Real.sqrt b < 1/4)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (ν : Measure (World N V E (2*n))) [IsProbabilityMeasure ν],
      (∀ᵐ ω ∂ν, Flow.Bounded K ω.1) →
      (∀ᵐ ω ∂ν, ∀ i, Mesh.maximum ω.2 i ≤ R) →
      Shift.Entropy ν (G.law (2*n) (Ito.size b n)) (B*t^2) →
      Large G a b A ν → Square G b D ν →
      Ito.size b n * (∫ ω, total G a b ω ∂ν) ≤ (2:ℝ)^36 *
        ((∫ ω, G.gain a (b/2) (now ω n) ∂ν) +
          (B + Fintype.card (Side E)) * t / Real.sqrt b +
          Fintype.card (Side E) * Real.exp (-(1/(2*Real.sqrt b))) + b*A + ε) := by
  filter_upwards [with_error G a w ht hy hB hA (half_pos hε),
    eventual_error G a w hD (half_pos hε)] with n hm hu ν _ hq hx he hl hd
  refine (hm ν hq hx he hl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_assoc _ _ (ε/2)]
  exact add_le_add le_rfl (by linarith only [hu ν hq hd])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
