module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.CubeShift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockFourier
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Averages of a single-site weight over the dyadic cubes of
continuity/quenched.md, lines 60 and 80–88. A positive lower bound
on the weight controls the logarithm of the translated average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open StatMech.FrontierA
open Periodic (cube cube_nonempty blockAverage)

variable {N : ℕ+} {W : Spin N → ℝ} {b B : ℝ}

def boxMean (a : ℕ) (W : Spin N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ((cube a).card : ℝ)⁻¹ * ∑ x ∈ cube a, W (σ x)

theorem continuous_boxMean (a : ℕ) (hW : Continuous W) : Continuous (boxMean a W) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ => hW.comp (continuous_apply x))

theorem boxMean_mem_Icc (a : ℕ) (hW : ∀ v, W v ∈ Set.Icc b B) (σ : SpinConfiguration N) :
    boxMean a W σ ∈ Set.Icc b B := by
  rw [boxMean, ← div_eq_inv_mul, ← Finset.expect_eq_sum_div_card]
  exact ⟨Finset.le_expect (cube_nonempty a) (fun x _ => (hW (σ x)).1),
    Finset.expect_le (cube_nonempty a) (fun x _ => (hW (σ x)).2)⟩

theorem continuous_log_boxMean (a : ℕ) (hW : Continuous W) (hb : 0 < b)
    (hw : ∀ v, W v ∈ Set.Icc b B) : Continuous (fun σ => Real.log (boxMean a W σ)) :=
  (continuous_boxMean a hW).log (fun σ => (hb.trans_le (boxMean_mem_Icc a hw σ).1).ne')

theorem abs_log_sub_log_le {u v : ℝ} (hb : 0 < b) (hu : b ≤ u) (hv : b ≤ v) :
    |Real.log u - Real.log v| ≤ |u-v| / b := by
  have h {x y : ℝ} (hx : b ≤ x) (hy : b ≤ y) :
      Real.log x - Real.log y ≤ |x-y| / b := by
    have hy' := hb.trans_le hy
    rw [← Real.log_div (hb.trans_le hx).ne' hy'.ne']
    calc
      _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos (hb.trans_le hx) hy')
      _ = (x-y) / y := by rw [sub_div, div_self hy'.ne']
      _ ≤ |x-y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy'.le
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hb hy
  exact abs_sub_le_iff.mpr ⟨h hu hv, by rw [abs_sub_comm]; exact h hv hu⟩

variable {a r : ℕ} {z : Site}

theorem abs_boxMean_shift_le (hr : r ≤ a) (hz : z ∈ cube r)
    (hW : ∀ v, |W v| ≤ B) (σ : SpinConfiguration N) :
    |boxMean a W (shift z σ) - boxMean a W σ| ≤
      6 * B * ((isingDyadicSide r : ℝ) / isingDyadicSide a) :=
  abs_cube_shift_le hr hz (f := fun x => W (σ x)) (fun x => hW (σ x))

theorem abs_log_boxMean_shift_le (hr : r ≤ a) (hz : z ∈ cube r) (hb : 0 < b)
    (hW : ∀ v, W v ∈ Set.Icc b B) (σ : SpinConfiguration N) :
    |Real.log (boxMean a W (shift z σ)) - Real.log (boxMean a W σ)| ≤
      6 * B / b * ((isingDyadicSide r : ℝ) / isingDyadicSide a) := by
  have h (v) : |W v| ≤ B := by
    rw [abs_of_nonneg (hb.le.trans (hW v).1)]
    exact (hW v).2
  refine (abs_log_sub_log_le hb (boxMean_mem_Icc a hW _).1 (boxMean_mem_Icc a hW _).1).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (abs_boxMean_shift_le hr hz h σ) hb.le

theorem boxMean_extendPeriod {T : Type} [AddCommGroup T] [DecidableEq T]
    (a : ℕ) (W : Spin N → ℝ) (π : Site →+ T) (hπ : Set.InjOn π (cube a : Set Site))
    (η : PeriodicConfig N T) :
    boxMean a W (extendPeriod π η) = blockAverage ((cube a).image π) (W ∘ η) 0 := by
  rw [boxMean, blockAverage, Finset.card_image_of_injOn hπ, Finset.sum_image hπ]
  simp only [zero_add, Function.comp_apply, extendPeriod]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
