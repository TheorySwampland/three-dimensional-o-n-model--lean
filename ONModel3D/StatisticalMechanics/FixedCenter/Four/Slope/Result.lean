module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Balance
import Mathlib.Tactic

/-! The final finite-mesh cost estimate, uniform in the angle of the
simultaneous rotation. The reduced form retains the actual spin observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope

open MeasureTheory Filter Four.Stream
open Leaf (Side)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b t C K R D B ε s Δ : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a v : E → ℝ}

theorem bound (G : Graph N V E) (a v : E → ℝ)
    (hd : Fill.Degree G) (w : Difference.Window b (2*C) R) (ht : 0 < t)
    (hy : t * Real.sqrt b < 1/4) (hD : 0 ≤ D)
    (hexp : Real.exp (Likelihood.L C K * (2*R)) ≤ 2)
    (hL : b * Likelihood.L C K ≤ 1/2097152) (hη : Excess.η b R ≤ 1/2097152)
    (ha : ∀ e, |a e| ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Resample.Valid G v (2*n) (Ito.size b n) C R →
      Shift.Entropy (Resample.law G v (2*n) (Ito.size b n) C K R)
      (G.law (2*n) (Ito.size b n)) (D*t^2) →
      ∀ θ : ℝ, Ito.size b n * (∫ ω, Balance.total G a b ω ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
        (2:ℝ)^36 * (Tilted.gain G a + D*t^2 +
          (D + Fintype.card (Side E)) * t / Real.sqrt b +
          Fintype.card (Side E) * Real.exp (-(1/(2*Real.sqrt b))) +
          b * 16 * Excess.η b R * (1+C) * Fintype.card (Side E) + ε) := by
  filter_upwards [eventually_gt_atTop 0, finite G a v hd w ht hy hD hexp hL hη hε]
    with n hn hu h he θ
  have hh := half_le θ h w ha he hn
  refine (hu h he θ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add (add_le_add (add_le_add (add_le_add hh le_rfl) le_rfl) le_rfl) le_rfl

theorem reduced_bound (G : Graph N V E) (a v : E → ℝ)
    (hd : Fill.Degree G) (w : Difference.Window b (2*C) R) (ht : 0 < t)
    (hy : t * Real.sqrt b < 1/4) (hD : 0 ≤ D)
    (hexp : Real.exp (Likelihood.L C K * (2*R)) ≤ 2)
    (hL : b * Likelihood.L C K ≤ 1/2097152) (hη : Excess.η b R ≤ 1/2097152)
    (ha : ∀ e, |a e| ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Resample.Valid G v (2*n) (Ito.size b n) C R →
      Shift.Entropy (Resample.law G v (2*n) (Ito.size b n) C K R)
      (G.law (2*n) (Ito.size b n)) (D*t^2) →
      ∀ θ : ℝ, Ito.size b n * (∫ ω, Balance.total G a b ω ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
        (2:ℝ)^36 * ((∫ ω, Real.log (Tilted.original G a ω.1.1) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) + D*t^2 +
          (D + Fintype.card (Side E)) * t / Real.sqrt b +
          Fintype.card (Side E) * Real.exp (-(1/(2*Real.sqrt b))) +
          b * 16 * Excess.η b R * (1+C) * Fintype.card (Side E) + ε) := by
  filter_upwards [eventually_gt_atTop 0, finite G a v hd w ht hy hD hexp hL hη hε]
    with n hn hu h he θ
  have hh := reduced_le θ h w ha he hn (show n ≤ 2*n by omega)
  rw [Ito.time_first b hn] at hh
  refine (hu h he θ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add (add_le_add (add_le_add (add_le_add hh le_rfl) le_rfl) le_rfl) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope
end
