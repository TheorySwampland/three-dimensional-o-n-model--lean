module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Initial
import Mathlib.Tactic

/-! Include the mesh origin in both bounds using the zero gain there and
the nonnegativity of the original log ratio and the entropy budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope

open MeasureTheory Filter Four.Stream
open Leaf (Side)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b t C K R D B ε s Δ : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a v : E → ℝ}

theorem budget {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (he : Shift.Entropy ν μ B) :
    0 ≤ B := by
  have h := he (Moment.zero μ) (integrable_const (0:ℝ)) (ae_of_all _ fun _ => le_rfl)
  simpa using h

variable {ν : Measure (World N V E m)} [IsProbabilityMeasure ν]

theorem upper_all (w : Difference.Window b C R) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b)
    (hs : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) (ha : ∀ e, |a e| ≤ 1)
    (h : Balance.Support C R ν) (he : Shift.Entropy ν (G.law m Δ) B)
    (hkm : k ≤ m) :
    Integrable (fun ω => G.gain a (k*Δ) (now ω k)) ν ∧
      (∫ ω, G.gain a (k*Δ) (now ω k) ∂ν) ≤ Tilted.gain G a + B ∧
      (∫ ω, G.gain a (k*Δ) (now ω k) ∂ν) ≤
        (∫ ω, Real.log (Tilted.original G a ω.1.1) ∂ν) + B := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst k
    have ho : 0 ≤ ∫ ω, Real.log (Tilted.original G a ω.1.1) ∂ν :=
      integral_nonneg fun ω => Real.log_nonneg (Tilted.original_ge G a _)
    simp only [Nat.cast_zero,zero_mul,initial,integral_zero]
    exact ⟨integrable_const _,add_nonneg (Tilted.gain_nonneg G a) (budget he),
      add_nonneg ho (budget he)⟩
  exact upper w hΔ hm hs ha h he hk hkm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope
end
