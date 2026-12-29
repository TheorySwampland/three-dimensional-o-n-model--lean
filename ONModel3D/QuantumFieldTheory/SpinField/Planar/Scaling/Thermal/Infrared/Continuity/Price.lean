module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Test

/-! Diverging record prices erase the normalized covariance, but the
same normalization leaves the next prediction nonzero. Even a single
shrinking limit with its transfer rule excludes this behavior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology

open Mode (power power_pos power_add)

variable {m C : ℝ → ℝ → ℝ} {S r z : ℕ → ℝ} {k : ℕ → ℕ} {e B a x : ℝ}

theorem Unbounded.diverge (h : Unbounded m e S) (hk : Tendsto k atTop atTop)
    (hu : ∀ i, ∀ j ≤ k i, peak m e S j < value m e (r i) (k i+1)) :
    Tendsto (fun i => value m e (r i) (k i+1)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨j,hj⟩ := h (max 1 b) (zero_lt_one.trans_le (le_max_left ..))
  filter_upwards [hk.eventually_ge_atTop j] with i hi
  exact (le_max_right ..).trans ((hj.trans (hu i j hi)).le)

theorem Selected.cancel {s z : ℝ} {j : ℕ} (h : Selected m e s j z) :
    value m e s (j+1) * z = power e j := by
  rw [value,power_add,pow_succ',mul_assoc (2:ℝ),mul_assoc,mul_comm _ z, h.doubled,
    mul_assoc,mul_inv_cancel₀ (power_pos ..).ne',mul_one]

theorem obstruction (hh : ∀ i, Selected m e (r i) (k i) (z i))
    (hv : Tendsto (fun i => value m e (r i) (k i+1)) atTop atTop)
    (hb : ∀ i, |power e (k i) * C (r i) (2^(k i)*r i)| ≤ B)
    (hr : Reads m C r (fun i => 2^(k i)*r i) z e a x) : False := by
  have hx : x ≠ 0 := by
    intro hx
    have ht := (hr.transfer hx).congr fun i => (hh i).doubled
    exact (inv_pos.mpr (power_pos e 1)).ne' (tendsto_nhds_unique tendsto_const_nhds ht)
  have ht := hv.atTop_mul_pos (abs_pos.mpr (mul_ne_zero hx hr.coupling.ne')) hr.here.abs
  obtain ⟨i,hi,hv'⟩ := ((ht.eventually_gt_atTop B).and (hv.eventually_gt_atTop 0)).exists
  rw [← abs_of_pos hv',← abs_mul,← mul_assoc,(hh i).cancel] at hi
  exact hi.not_ge (hb i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
