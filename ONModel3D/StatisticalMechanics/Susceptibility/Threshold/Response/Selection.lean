module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp

/-! On dyadic scales, a linear bound for the integral in the scale
index gives a cubic bound almost everywhere. The exceptional null set
can be chosen once for countably many tests. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The coefficient in the integral bound may depend on the test.
The starting index of the cubic bound may also depend on the point. -/
theorem ae_cubic {ι : Type*} [Countable ι] {G : ι → ℕ → α → ℝ≥0∞}
    (hm : ∀ i n, AEMeasurable (G i n) μ)
    (hu : ∀ i, ∃ C : ℝ, ∀ n : ℕ, (∫⁻ x, G i n x ∂μ) ≤ ENNReal.ofReal (C * (n + 1 : ℝ))) :
    ∀ᵐ x ∂μ, ∀ i, ∀ᶠ n in atTop, G i n x < ENNReal.ofReal ((n + 1 : ℝ) ^ 3) := by
  rw [ae_all_iff]
  intro i
  obtain ⟨C, hC⟩ := hu i
  let bad (n : ℕ) := {x | ENNReal.ofReal ((n + 1 : ℝ) ^ 3) ≤ G i n x}
  have hbad (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal (C * (1 / (n + 1 : ℝ) ^ 2)) := by
    have hp : 0 < (n + 1 : ℝ) ^ 3 := by positivity
    refine (meas_ge_le_lintegral_div (hm i n) (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right (hC n) _).trans_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hp]
    congr 1
    field_simp
  have hs : Summable (fun n : ℕ => C * (1 / (n + 1 : ℝ) ^ 2)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using h.mul_left C
  have hfin := (lt_of_le_of_lt (tsum_le_tsum hbad) hs.tsum_ofReal_lt_top).ne
  filter_upwards [ae_eventually_notMem hfin] with x hx
  exact hx.mono fun n hn => lt_of_not_ge hn

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
