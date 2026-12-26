module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Variance
import Mathlib.Tactic

/-! The binomial expansion is nonnegative at nonnegative tilt. Summing
the factorial estimates bounds the directed exponential moment. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

open Arrow Finset
open Five.Angular (Flow)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ}

theorem hasSum_binomial (w : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => (n.descFactorial k : ℝ) * ((Real.exp w - 1) ^ k / k.factorial))
      (Real.exp (w * n)) := by
  let f (k : ℕ) := (n.descFactorial k : ℝ) * ((Real.exp w - 1) ^ k / k.factorial)
  have he : ∑ k ∈ range (n + 1), f k = Real.exp (w * n) := by
    rw [Real.exp_mul_natCast]
    calc
      _ = ((Real.exp w - 1) + 1) ^ n := by
        rw [add_pow]
        refine sum_congr rfl fun k _ => ?_
        simp only [f, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, one_pow, mul_one]
        field_simp
      _ = Real.exp w ^ n := by rw [sub_add_cancel]
  rw [← he]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [mem_range] at hk
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]

theorem mgf_arrow (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (a : E × Bool) {w : ℝ} (hw : 0 ≤ w) :
    avg u v J t (fun m => Real.exp (w * m a)) ≤
      Real.exp ((Real.exp w - 1) * avg u v J t (fun m => m a)) := by
  let c := Real.exp w - 1
  let d := avg u v J t (fun m => m a)
  let f (m : Flow E) (k : ℕ) :=
    law u v J t m * (m a).descFactorial k * (c ^ k / k.factorial)
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.one_le_exp hw)
  have hf (m : Flow E) :
      HasSum (f m) (law u v J t m * Real.exp (w * m a)) :=
    ((hasSum_binomial w (m a)).mul_left _).congr_fun fun _ => mul_assoc _ _ _
  have hn : 0 ≤ Function.uncurry f := by
    intro p
    exact mul_nonneg (mul_nonneg (law_nonneg u v hJ t _) (Nat.cast_nonneg _)) (by positivity)
  have hs : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg hn).mpr ⟨fun m => (hf m).summable, ?_⟩
    exact (moment_exp_arrow u v hJ t a w).hasSum.summable.congr fun m => (hf m).tsum_eq.symm
  have he : HasSum (fun k : ℕ => (c * d) ^ k / k.factorial) (Real.exp (c * d)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  calc
    _ = ∑' m, ∑' k, f m k := tsum_congr fun m => (hf m).tsum_eq.symm
    _ = ∑' k, ∑' m, f m k := hs.tsum_comm.symm
    _ ≤ _ := by
      refine hasSum_le (fun k => ?_) hs.prod_symm.prod.hasSum he
      change (∑' m, f m k) ≤ (c * d) ^ k / k.factorial
      simp only [f, tsum_mul_right, mul_pow]
      refine le_trans (b := d ^ k * (c ^ k / k.factorial))
        (mul_le_mul_of_nonneg_right (avg_desc_le hoff hJ t a k) (by positivity)) ?_
      exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
