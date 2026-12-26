module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Entropy
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Transfer

/-! Amplified gain and the initial error on the same resampled law that
carries the quadratic entropy budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready

open MeasureTheory Four.Stream
open Regime (C b R)
open Leaf (Side)

variable {N : ℕ+} {V E : Type}
  {G : Graph N V E} {v : E → ℝ} {t : ℝ} {n : ℕ}

variable [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]

theorem bound (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hd : Fill.Degree G) (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e)
    {j : Fin (2*n)} (hj : j ∈ Ito.later n) (l : ℕ) :
    4^l * Tilted.gain G v ≤ (∫ ω, G.gain (fun e => 2^l*v e)
      (Ito.time (b t) n j.val) (now ω j.val) ∂law G v t n) +
      4^l * Pay.start N G.β t (Ito.time (b t) n j.val) (Fintype.card (Side E)) := by
  have hp := repair r hv hn hd hr hj
  have hs := r.window.pos (Ito.time_mem r.time hn hj).1
  refine (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 4^l)).trans ?_
  rw [mul_add, ← integral_const_mul]
  exact add_le_add (integral_mono ((integrable_gain r hv hn hj v).const_mul _)
    (integrable_gain r hv hn hj _) (fun ω => gain_pow G v hs (now ω j.val) l)) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready
end
