module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single intermediate depth for all windows. The last part of the
tower occupies a small fixed fraction, chosen after the constants in
the derivative bounds. Its mesh is exponentially small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Intermediate

open Filter
open scoped Topology

/-- Number of steps without a terminal calibration. -/
def tail (k m : ℕ) := m / (k+1)

/-- Last calibrated level. -/
def stop (k m : ℕ) := m - tail k m

theorem add (k m : ℕ) : stop k m + tail k m = m :=
  Nat.sub_add_cancel (Nat.div_le_self _ _)

theorem ratio (k m : ℕ) : k * tail k m ≤ stop k m := by
  have h := Nat.div_mul_le_self m (k+1)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h
  exact Nat.le_sub_of_add_le h

theorem tail_tendsto (k : ℕ) : Tendsto (tail k) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a*(k+1))] with m hm
  exact (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr hm

theorem stop_tendsto {k : ℕ} (hk : 0 < k) : Tendsto (stop k) atTop atTop :=
  tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left _ hk).trans (ratio k m))
    (tail_tendsto k)

theorem radius (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * r ^ tail k m + r ^ tail k m) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp (tail_tendsto k)
  have hm := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr').comp
    (tail_tendsto k)).const_mul ((2 * ((k:ℝ)+1)) ^ 2)
  rw [mul_zero] at hm
  have he : Tendsto (fun m : ℕ => (m:ℝ)^2 * r ^ tail k m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (.of_forall fun m => by positivity) ?_
    filter_upwards [(tail_tendsto k).eventually (eventually_ge_atTop 1)] with m h
    have hx : m ≤ 2*(k+1)*tail k m := by
      have ha := Nat.mod_add_div m (k+1)
      have hb := Nat.mod_lt m (show 0 < k+1 by omega)
      have hc := Nat.le_mul_of_pos_right (k+1) (show 0 < m / (k+1) from h)
      unfold tail
      rw [mul_assoc, two_mul]
      omega
    have hy : (m:ℝ) ≤ 2*((k:ℝ)+1) * (tail k m : ℝ) := by exact_mod_cast hx
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hy 2)
      (pow_nonneg hr _)).trans ?_
    simp only [Function.comp_apply]
    exact le_of_eq (by ring)
  simpa only [add_zero, Function.comp_apply] using he.add ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Intermediate
