module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The choice of the lengths of the alternating table at a fixed frequency.
With half-widths of order `n^4`, cubes of side `n^8`, strips of width `n^5` and
a collar `n^7`, every error of the table estimate vanishes for large `n`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open Filter
open scoped Topology

/-- The sum of the errors for half-width `l`, side `m`, strip width `k` and
collar `d`, with the trace of the prediction replaced by its bound. -/
def budget (β : ℝ) (q l m k d : ℕ) : ℝ :=
  β * (q * (24 / l + 8 / m) + (2 * Real.sqrt (8 * (l / k) + 8 * (l / m)) +
    (8 * (l / k) + 8 * (l / m)))) +
  7890075648 * (((m:ℝ)^3)⁻¹ * (k * l^2 * (1 + Real.log (2 * l)) * (900 * β^2 * m^2 / d))) +
  32 * β * (l / k) + (72 * β / m + 33 * β * Real.sqrt (d / m))

/-- A continuous bound of the errors as a function of `1/n`. -/
def budgetBound (β : ℝ) (q : ℕ) (u : ℝ) : ℝ :=
  β * (q * (24 * u^4 + 8 * u^8) + (2 * Real.sqrt (8 * u + 8 * u^4) + (8 * u + 8 * u^4))) +
  7890075648 * (900 * β^2 * (2 * u^2 + 4 * u)) + 32 * β * u + (72 * β * u^8 + 33 * β * Real.sqrt u)

theorem log_scale_le {n : ℕ} (hn : 0 < n) :
    1 + Real.log (2 * ((n^4 : ℕ) : ℝ)) ≤ 2 + 4 * n := by
  have h0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := Real.log_le_sub_one_of_pos h0
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [Nat.cast_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith

theorem budget_le (β : ℝ) (q : ℕ) {n : ℕ} (hn : 0 < n) :
    budget β q (n^4) (n^8) (n^5) (n^7) ≤ budgetBound β q (n:ℝ)⁻¹ := by
  have h0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (n:ℝ) ≠ 0 := h0.ne'
  have e1 : (((n^4 : ℕ) : ℝ) / ((n^5 : ℕ) : ℝ)) = (n:ℝ)⁻¹ := by push_cast; field_simp
  have e2 : (((n^4 : ℕ) : ℝ) / ((n^8 : ℕ) : ℝ)) = (n:ℝ)⁻¹^4 := by push_cast; field_simp
  have e3 : (((n^7 : ℕ) : ℝ) / ((n^8 : ℕ) : ℝ)) = (n:ℝ)⁻¹ := by push_cast; field_simp
  have e4 : (24 / ((n^4 : ℕ) : ℝ)) = 24 * (n:ℝ)⁻¹^4 := by push_cast; field_simp
  have e5 (c : ℝ) : (c / ((n^8 : ℕ) : ℝ)) = c * (n:ℝ)⁻¹^8 := by push_cast; field_simp
  have e6 (x : ℝ) : ((((n^8 : ℕ) : ℝ))^3)⁻¹ * (((n^5 : ℕ) : ℝ) * ((n^4 : ℕ) : ℝ)^2 * x *
      (900 * β^2 * ((n^8 : ℕ) : ℝ)^2 / ((n^7 : ℕ) : ℝ))) = 900 * β^2 * ((n:ℝ)⁻¹^2 * x) := by
    push_cast
    field_simp
  have e7 : (n:ℝ)⁻¹^2 * (1 + Real.log (2 * ((n^4 : ℕ) : ℝ))) ≤ 2 * (n:ℝ)⁻¹^2 + 4 * (n:ℝ)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (log_scale_le hn) (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [budget, budgetBound, e1, e2, e3, e4, e5, e5, e6]
  have h := mul_le_mul_of_nonneg_left e7 (show 0 ≤ 900 * β^2 by positivity)
  linarith

/-- All errors are small on a suitable scale. -/
theorem exists_scale (β : ℝ) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 8 ≤ n ∧ budget β q (n^4) (n^8) (n^5) (n^7) ≤ ε := by
  have hc : Continuous (budgetBound β q) := by
    unfold budgetBound
    fun_prop
  have h0 : budgetBound β q 0 = 0 := by simp [budgetBound]
  have ht : Tendsto (fun n : ℕ => budgetBound β q (n:ℝ)⁻¹) atTop (𝓝 0) :=
    h0 ▸ (hc.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨n, h1, h2⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 8)).exists
  exact ⟨n, h2, (budget_le β q (by omega)).trans h1.le⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end
