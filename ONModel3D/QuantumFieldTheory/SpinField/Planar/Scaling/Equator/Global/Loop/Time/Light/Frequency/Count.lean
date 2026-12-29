module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Clock

/-! # Frequency order and transfer step counts -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter
open scoped Topology

def order (κ r : ℝ) : ℕ := ⌊κ * r⌋₊

theorem order_limit {κ : ℝ} (hκ : 0 < κ) : Tendsto (order κ) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop ((n : ℝ) / κ)] with r hr
  exact Nat.le_floor (by simpa only [mul_comm r κ] using (div_le_iff₀ hκ).mp hr)

private theorem tick_succ_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => ((Energy.ticks r t : ℝ) + 1) * r⁻¹) atTop (𝓝 t) := by
  simpa only [add_mul, one_mul, add_zero] using
    (Energy.tick_limit ht).add tendsto_inv_atTop_zero

theorem ratio_limit {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    Tendsto (fun r => ((order κ r : ℝ) + 1) / ((Energy.ticks r s : ℝ) + 1))
      atTop (𝓝 (κ / s)) := by
  refine ((tick_succ_limit hκ).div (tick_succ_limit hs) hs.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Pi.div_apply, mul_div_mul_right _ _ (inv_ne_zero hr.ne')]
  simp only [order, Energy.ticks, mul_comm r κ]

theorem order_short {κ s : ℝ} (hκ : 0 < κ) (hs : 1400 * κ < s) :
    ∀ᶠ r in atTop, 1400 * order κ r ≤ Energy.ticks r s := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  apply Nat.le_floor
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  calc
    1400 * (order κ r : ℝ) ≤ 1400 * (κ * r) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hκ.le hr)) (Nat.cast_nonneg 1400)
    _ = (1400 * κ) * r := (mul_assoc _ _ _).symm
    _ ≤ s * r := mul_le_mul_of_nonneg_right hs.le hr
    _ = r * s := mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
