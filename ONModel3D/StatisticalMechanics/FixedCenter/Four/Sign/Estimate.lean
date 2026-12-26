module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Conditional
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Relative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! At the scale of the entire longitudinal mean and transverse variance,
both signs of the exponential test have bounded expectation. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open LeeYang Moderate.Compare
open LayerBridge.Capacity (mean_add mean_le)
open Large.Plane (energy)
open Column (mag spread)

private theorem test_le {t m R : ℝ} (hR : 0 < R) (ht : |t| = 1 / (4 * R)) (hm : |m| ≤ R) :
    Real.exp (t * m + 16 * R ^ 2 * t ^ 2) ≤ 16 := by
  have h1 : t * m ≤ 1 / 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ht]
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by field_simp)
  have h2 : 16 * R ^ 2 * t ^ 2 = 1 := by
    rw [← sq_abs t, ht]
    field_simp
    ring
  refine le_trans (b := Real.exp 2) (Real.exp_le_exp.mpr (by linarith only [h1, h2])) ?_
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  exact (mul_self_le_mul_self (Real.exp_pos _).le (show Real.exp 1 ≤ 4 by
    linarith only [Real.exp_one_lt_d9])).trans_eq (by norm_num)

variable {V E : Type} [Fintype V] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g c : V → ℝ} {U : (V → Spin N) → ℝ} {R K : ℝ}

variable (h : Easy hab J g U) (u v : E → V)
include h

local notation "H" => energy a u v J g U

theorem test_mean_le (hc : ∀ i, 0 ≤ c i) (hR : 0 < R)
    (hB : mean H (projection c a) ^ 2 + spread (mean H) b c ≤ R ^ 2) :
    mean H (fun σ => tail R (projection c a σ)) ≤ 32 := by
  have hk : spread (mean H) b c ≤ R ^ 2 := (le_add_of_nonneg_left (sq_nonneg _)).trans hB
  have hm := abs_le_of_sq_le_sq ((le_add_of_nonneg_right
    (Column.spread_nonneg H b c)).trans hB) hR.le
  have he (t : ℝ) (ht : |t| = 1 / (4 * R)) :
      mean H (fun σ => Real.exp (t * projection c a σ)) ≤ 16 :=
    (Column.subgaussian h u v hc hR hk ht.le).trans (test_le hR ht hm)
  have hs (t : ℝ) : Continuous fun σ => Real.exp (t * projection c a σ) :=
    ((continuous_projection c a).const_mul t).rexp
  unfold tail
  rw [mean_add _ (hs _) (hs _) (h.continuous_energy u v)]
  exact (add_le_add (he _ (abs_of_pos (by positivity)))
    (he _ ((abs_neg _).trans (abs_of_pos (by positivity))))).trans_eq (by norm_num)

theorem estimate (hc : ∀ i, 0 ≤ c i) (j : V) (hR : 0 < R) (hK : 0 ≤ K)
    (hj : mag (mean H) a j ≤ Real.exp (-K))
    (hB : mean H (projection c a) ^ 2 + spread (mean H) b c ≤ R ^ 2) :
    ∑ i, c i * triple (mean H) a b i j ≤ constant * Real.exp (-K) * (1 + K) ^ 2 * R :=
  (raw h u v hc j hR hK).trans (price_le hR hK hj (test_mean_le h u v hc hR hB))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
