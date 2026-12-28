module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
import Mathlib.Analysis.PSeries
import Mathlib.Order.Filter.AtTopBot.Floor

/-! The cube-root times have vanishing gaps with summable squares.
All powers of the smoothing error are summable at these times too.
The preceding sample at a real time t is selected by floor(t³). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Series

open Critical Filter
open Speed (error)
open scoped Topology

def time (j : ℕ) : ℝ := (j : ℝ) ^ (3⁻¹ : ℝ)

def gap (j : ℕ) : ℝ := time (j + 1) - time j

def index (t : ℝ) : ℕ := ⌊t ^ 3⌋₊

theorem time_nonneg (j : ℕ) : 0 ≤ time j := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem cube (j : ℕ) : time j ^ 3 = j := by
  simpa only [time, Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) j) (by decide : (3 : ℕ) ≠ 0)

theorem increasing : StrictMono time := by
  intro i j h
  rw [← pow_lt_pow_iff_left₀ (time_nonneg i) (time_nonneg j) (by decide : (3 : ℕ) ≠ 0),
    cube, cube]
  exact Nat.cast_lt.mpr h

theorem gap_pos (j : ℕ) : 0 < gap j := sub_pos.mpr (increasing (Nat.lt_succ_self j))

theorem tendsto_time : Tendsto time atTop atTop :=
  (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 3⁻¹)).comp tendsto_natCast_atTop_atTop

theorem tendsto_index : Tendsto index atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop (by simp))

theorem bracket {t : ℝ} (ht : 0 ≤ t) : time (index t) ≤ t ∧ t < time (index t + 1) := by
  rw [← pow_le_pow_iff_left₀ (time_nonneg _) ht (by decide : (3 : ℕ) ≠ 0),
    ← pow_lt_pow_iff_left₀ ht (time_nonneg _) (by decide : (3 : ℕ) ≠ 0), cube, cube,
    Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

theorem gap_sq_le {j : ℕ} (hj : 0 < j) :
    gap j ^ 2 ≤ ((j : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
  have h : 0 < time j := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _
  have he : gap j * (time (j + 1) ^ 2 + time (j + 1) * time j + time j ^ 2) = 1 := by
    calc
      _ = time (j + 1) ^ 3 - time j ^ 3 := by unfold gap; ring
      _ = _ := by rw [cube, cube, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have hu : gap j * time j ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (add_nonneg (sq_nonneg _) (mul_nonneg (time_nonneg _) h.le))) (gap_pos j).le).trans_eq he
  have ht : (j : ℝ) ^ (4 / 3 : ℝ) = (time j ^ 2) ^ 2 := by
    rw [← pow_mul, time, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [ht, ← inv_pow]
  rw [← one_div]
  exact pow_le_pow_left₀ (gap_pos j).le ((le_div_iff₀ (by positivity)).mpr hu) _

theorem summable_gap_sq : Summable (fun j => gap j ^ 2) := by
  apply (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 4 / 3)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact gap_sq_le hj

theorem tendsto_gap : Tendsto gap atTop (𝓝 0) := by
  simpa only [Real.sqrt_sq (gap_pos _).le, Real.sqrt_zero] using summable_gap_sq.tendsto_atTop_zero.sqrt

theorem summable_error {ξ σ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    Summable (fun j => error ξ (time j) ^ σ) := by
  simpa only [Speed.time, zero_add, one_mul, time, error, Real.rpow_mul (Nat.cast_nonneg _)] using
    Speed.summable_error 0 zero_lt_one (mul_pos (by positivity : (0 : ℝ) < 3⁻¹) hξ) hσ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Series
end
