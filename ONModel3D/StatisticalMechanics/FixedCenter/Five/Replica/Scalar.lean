module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extracting the square root of the number of replicas from a signed
integral bound. The sign of the difference of forecasts is unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

variable {a ε n z x y U Z : ℝ}

theorem initial_scalar (ha : 0 < a) (hε : |ε| = 1) (hU : 0 ≤ U)
    (hS : a * Real.sqrt n * x - a * ε * U ≤ Z) :
    Real.sqrt n * x - U ≤ Z / a := by
  rw [le_div_iff₀ ha]
  have h := mul_le_mul_of_nonneg_right ((le_abs_self ε).trans_eq hε) (mul_nonneg ha.le hU)
  linarith only [h, hS]

theorem signed_gap_le (hn : 0 ≤ n) (hε : |ε| = 1)
    (hU : 0 ≤ U) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ε * (U - (U + n * x + n * y) / (2 * n + 1)) ≤ U + x + y := by
  let m := (U + n * x + n * y) / (2 * n + 1)
  have hm : 0 ≤ m := by unfold m; positivity
  have hm' : m ≤ U + x + y := by
    unfold m
    rw [div_le_iff₀ (by positivity : 0 < 2 * n + 1)]
    linarith only [hx, hy, mul_nonneg hn hU, mul_nonneg hn hx, mul_nonneg hn hy]
  change ε * (U - m) ≤ _
  apply (le_abs_self _).trans
  rw [abs_mul, hε, one_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sqrt_le_four_scaled (hn : 0 ≤ n) (hz : 1 / 2 ≤ z) :
    Real.sqrt n ≤ 4 * (z * Real.sqrt (n / 2)) := by
  have hs : Real.sqrt n / 2 ≤ Real.sqrt (n / 2) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [Real.sq_sqrt hn, hn]
  linarith only [hs, mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg (n / 2))]

theorem increment_scalar (ha : 0 < a) (hn : 0 ≤ n) (hz : 1 / 2 ≤ z) (hε : |ε| = 1)
    (hU : 0 ≤ U) (hx : 0 ≤ x) (hy : 0 ≤ y) (hZ : 0 ≤ Z)
    (hS : a * z * Real.sqrt (n / 2) * (x - y) -
      a * ε * (U - (U + n * x + n * y) / (2 * n + 1)) ≤ Z) :
    Real.sqrt n * (x - y) - 4 * (U + x + y) ≤ 4 * (Z / a) := by
  rcases le_total x y with h | h
  · have hs := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg n) (sub_nonpos.mpr h)
    exact (sub_nonpos.mpr (hs.trans (by positivity))).trans (by positivity)
  have hg := signed_gap_le hn hε hU hx hy
  have hk : z * Real.sqrt (n / 2) * (x - y) -
      ε * (U - (U + n * x + n * y) / (2 * n + 1)) ≤ Z / a := by
    rw [le_div_iff₀ ha]
    linarith only [hS]
  have hs := mul_le_mul_of_nonneg_right (sqrt_le_four_scaled hn hz) (sub_nonneg.mpr h)
  linarith only [hs, hk, hg]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
