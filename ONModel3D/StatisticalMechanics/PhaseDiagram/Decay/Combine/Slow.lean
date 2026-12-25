module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The last step of the combination over real sequences: a sequence whose square is
paid by `√j` times a summable one falls below some small negative power,
non-gaussianity/summable/contact.md (2). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter
open scoped Topology

/-- The contact bound excludes a sequence above every small negative power. -/
theorem false_of_slow {m D : ℕ → ℝ} {K B : ℝ} {a : ℕ} (hm : ∀ᶠ j in atTop, 0 < m j)
    (sD : Summable D) (hK : 0 < K)
    (contact : ∀ᶠ j : ℕ in atTop, m j ^ 2 ≤ K * Real.sqrt j * D j)
    (hB : ∀ j : ℕ, a ≤ j → -Real.log (m j) ≤ B + Real.log (2 + j) / 4) : False := by
  have hsum : Summable fun j : ℕ => 1 / ((j + 2 : ℕ) : ℝ) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun j => K * Real.exp (2 * B) * D j)
      (sD.mul_left _) ?_
    filter_upwards [contact, hm, eventually_ge_atTop a] with j h₁ h₂ h₃
    have hj : (0 : ℝ) < 2 + j := by positivity
    have h₄ : Real.exp (-(2 * B)) / Real.sqrt (2 + j) ≤ m j ^ 2 := by
      have h := hB j h₃
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hj, ← Real.exp_sub,
        ← Real.exp_log (pow_pos h₂ 2), Real.exp_le_exp, Real.log_pow]
      have hlog : 0 ≤ Real.log (2 + (j : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
      push_cast
      linarith
    have hs : Real.sqrt j ≤ Real.sqrt (2 + j) := Real.sqrt_le_sqrt (by linarith)
    have hD : 0 < D j := pos_of_mul_pos_right ((pow_pos h₂ 2).trans_le h₁) (by positivity)
    have h₅ := (h₄.trans h₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hK.le) hD.le)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hj), show K * Real.sqrt (2 + j) * D j * Real.sqrt (2 + j) =
      K * D j * (Real.sqrt (2 + j) * Real.sqrt (2 + j)) by ring, Real.mul_self_sqrt hj.le,
      Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)] at h₅
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    push_cast
    linarith
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hsum)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
