module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Grid
import Mathlib.Tactic

/-! The same snapshot test gives upper bounds by the lattice gain and by
the actual average log ratio of the original spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope

open MeasureTheory Filter Four.Stream
open Leaf (Side)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b t C K R D B ε s Δ : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a v : E → ℝ}

variable {ν : Measure (World N V E m)} [IsProbabilityMeasure ν]

theorem upper (w : Difference.Window b C R) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b)
    (hs : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) (ha : ∀ e, |a e| ≤ 1)
    (h : Balance.Support C R ν) (he : Shift.Entropy ν (G.law m Δ) B)
    (hk : 0 < k) (hkm : k ≤ m) :
    Integrable (fun ω => G.gain a (k*Δ) (now ω k)) ν ∧
      (∫ ω, G.gain a (k*Δ) (now ω k) ∂ν) ≤ Tilted.gain G a + B ∧
      (∫ ω, G.gain a (k*Δ) (now ω k) ∂ν) ≤
        (∫ ω, Real.log (Tilted.original G a ω.1.1) ∂ν) + B := by
  have h₀ : 0 < (k:ℝ)*Δ := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hkm) hΔ.le
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (Endpoint.cost_nonneg zero_le_one)).trans hs
  have hi := integrable_gain w G a h h₀ (h₁.trans hm) hkm
  have hp := snapshot_preserving G hΔ hkm
  exact ⟨hi,variation he ((Tilted.moment G ha h₀ h₂).comp hp) hi,
    relative he ((Tilted.reduced_moment G ha h₀ h₂).comp hp) hi
      (integrable_original w G a h)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope
end
