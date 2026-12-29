module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Projection

/-! At a selected record the doubled wall survives normalization. Its
shrinking limit must therefore have nonzero coupling to the outer test.
A persistent strict lower bound for the doubling ratio detects the energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology

open Mode (power power_pos)

variable {m C : ℝ → ℝ → ℝ} {p e a x b : ℝ}
  {r S z : ℕ → ℝ} {k : ℕ → ℕ}

theorem large (hr : ∀ i, 1 ≤ r i) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => (2:ℝ)^(k i) * r i) atTop atTop :=
  tendsto_atTop_mono (fun i => le_mul_of_one_le_right (by positivity) (hr i))
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).comp hk)

theorem shrinks (hr : ∀ i, 1 ≤ r i) (hk : Tendsto k atTop atTop)
    (h : ∀ i, Selected m p (r i) (k i) (z i)) :
    Shrinks m p r (fun i => (2:ℝ)^(k i) * r i) z := by
  refine ⟨hr,?_,fun i => (h i).positive,fun l b hb => ?_⟩
  · refine ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).comp hk).inv_tendsto_atTop.congr
      fun i => ?_
    rw [mul_comm, ← div_div, div_self (zero_lt_one.trans_le (hr i)).ne', one_div]
    rfl
  filter_upwards [hk.eventually_ge_atTop l] with i hi
  exact ((h i).back l hi).trans_lt hb

theorem test (h : Reads m C r S z e a x) (hz : ∀ i, 0 < z i)
    (hd : ∀ i, z i * m (r i) (2 * S i) = (power p 1)⁻¹)
    (hc : ∀ i, 0 ≤ C (r i) (S i))
    (hb : ∀ i, (2:ℝ)^(-b) * C (r i) (S i) ≤ C (r i) (2 * S i)) : e ≤ b := by
  have hx : x ≠ 0 := by
    intro hx
    have ht := (h.transfer hx).congr hd
    exact (inv_pos.mpr (power_pos p 1)).ne' (tendsto_nhds_unique tendsto_const_nhds ht)
  have hp : 0 < x*a := lt_of_le_of_ne
    (ge_of_tendsto h.here (Eventually.of_forall fun i => mul_nonneg (hz i).le (hc i)))
    (mul_ne_zero hx h.coupling.ne').symm
  have hh : (2:ℝ)^(-b) * (x*a) ≤ (2:ℝ)^(-e) * (x*a) := by
    refine le_of_tendsto_of_tendsto ((h.here).const_mul _) h.twice (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb i) (hz i).le
  exact le_of_not_gt fun he => hh.not_gt (mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg he)) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
