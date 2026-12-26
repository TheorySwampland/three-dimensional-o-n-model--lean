module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Turn
import Mathlib.Tactic

/-! Apply the cumulative pressure inequality with constants chosen before
any mesh size, valid law or rotation is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope

open MeasureTheory Filter Four.Stream
open Leaf (Side)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b t C K R D B ε s Δ : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a v : E → ℝ}

theorem amplitude_nonneg (E : Type) [Fintype E] (w : Difference.Window b (2*C) R) :
    0 ≤ 16 * Excess.η b R * (1+C) * (Fintype.card (Side E) : ℝ) := by
  have hc : 0 ≤ C := by linarith only [w.hK]
  have := Excess.η_nonneg b R w.hR
  positivity

theorem finite (G : Graph N V E) (a v : E → ℝ)
    (hd : Fill.Degree G) (w : Difference.Window b (2*C) R) (ht : 0 < t)
    (hy : t * Real.sqrt b < 1/4) (hD : 0 ≤ D)
    (hexp : Real.exp (Likelihood.L C K * (2*R)) ≤ 2)
    (hL : b * Likelihood.L C K ≤ 1/2097152) (hη : Excess.η b R ≤ 1/2097152)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Resample.Valid G v (2*n) (Ito.size b n) C R →
      Shift.Entropy (Resample.law G v (2*n) (Ito.size b n) C K R)
      (G.law (2*n) (Ito.size b n)) (D*t^2) →
      ∀ θ : ℝ, Ito.size b n * (∫ ω, Balance.total G a b ω ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
        (2:ℝ)^36 * ((∫ ω, G.gain a (b/2) (now ω n) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) +
          (D + Fintype.card (Side E)) * t / Real.sqrt b +
          Fintype.card (Side E) * Real.exp (-(1/(2*Real.sqrt b))) +
          b * 16 * Excess.η b R * (1+C) * Fintype.card (Side E) + ε) := by
  have hA := amplitude_nonneg E w
  have hQ := (Reload.factor_pos G C (Tilted.gain G (fun e => 2*v e))).le
  filter_upwards [eventually_gt_atTop 0, Balance.bound G a w ht hy hD hA hQ hε]
    with n hn hu h he θ
  have := Excess.mapped_probability θ h K
  have hv := Excess.mapped_support θ h K
  have hb := hu _ hv.center hv.path (entropy θ he)
    (Excess.bound a θ h w hn hexp hL hη) (fun {_} hm hi => square θ h hd K hm hi)
  exact hb.trans_eq (by simp only [mul_assoc])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope
end
