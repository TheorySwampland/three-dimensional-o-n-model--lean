module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Transfer
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Pair
import Mathlib.Tactic

/-! The total large-count contribution to either one-step pressure
balance under the rotated, resampled law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a t : E → ℝ}

theorem bound (a : E → ℝ) (θ : ℝ)
    (h : Resample.Valid G t (2*n) (Ito.size b n) C R)
    (w : Difference.Window b (2*C) R) (hn : 0 < n)
    (hexp : Real.exp (Likelihood.L C K * (2*R)) ≤ 2)
    (hL : b * Likelihood.L C K ≤ 1/2097152) (hη : η b R ≤ 1/2097152) :
    Balance.Large G a b (16 * η b R * (1+C) * (Fintype.card (Side E) : ℝ))
      ((Resample.law G t (2*n) (Ito.size b n) C K R).map (Rotation.world G θ)) := by
  have := mapped_probability θ h K
  have hv := mapped_support θ h K
  have hm : ((2*n : ℕ):ℝ) * Ito.size b n ≤ b := (Ito.time_last b hn).le
  intro rev j hj
  have hs := Balance.node_time w.hb hn hj rev
  have hk := Balance.node_le rev j
  refine (sum_le_sum fun i _ => pair w G a hv hn rev hj i
    (coordinate w a θ h hm hexp hL hη hs rev j i)).trans_eq ?_
  unfold Balance.charge
  rw [integral_finsetSum _ (fun i _ => integrable_cost w G a hv hs hk i),
    ← mul_sum,sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul,
    mul_comm (Fintype.card (Side E) : ℝ)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end
