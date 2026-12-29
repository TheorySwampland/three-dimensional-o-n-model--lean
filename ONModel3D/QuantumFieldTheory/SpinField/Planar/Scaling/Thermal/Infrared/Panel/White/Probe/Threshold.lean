module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both response thresholds follow from a single finite magnetic row.
Only the outer radius needs to lie below the mass cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe

open StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open NonGaussian.Qualification (amplitude)

theorem separated {K : ℝ} (ht : Current.BoundedTwist) (_hK : 1 ≤ K) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (β : Length.Band) (l d : ℕ), 1 ≤ l → D*l ≤ d →
      (d:ℝ)*m β ≤ 1 → K * leg (XY.freeState β) d / leg (XY.freeState β) l ≤ 1/16 := by
  obtain ⟨α,C,ha,_,hc,h⟩ := Power.rows_of_current ht
  obtain ⟨q,hq⟩ := exists_nat_ge (256 * K^2 * C)
  let D := max 2 q
  have hD : 2 ≤ D := le_max_left ..
  refine ⟨D,hD,fun β l d hl hd hm => ?_⟩
  have hr := h β β.property d hm
  have hld : l ≤ d := by nlinarith
  have hL : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hD' : (D:ℝ) ≤ (d:ℝ)/l := (le_div_iff₀ hL).mpr (by exact_mod_cast hd)
  have hu : 1 ≤ (d:ℝ)/l := (one_le_div hL).mpr (Nat.cast_le.mpr hld)
  have hv : (d:ℝ)/l ≤ C * (NonGaussian.Threshold.axial (XY.freeState β) l /
      NonGaussian.Threshold.axial (XY.freeState β) d) := by
    refine le_trans ?_ (hr.magnetic l d hl hld le_rfl)
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hu (le_add_of_nonneg_right ha.le :
        (1:ℝ) ≤ 1+α))
  have hp := ((hq.trans (Nat.cast_le.mpr (le_max_right 2 q))).trans hD').trans hv
  rw [← mul_div_assoc,le_div_iff₀ (hr.free.axial_pos _),mul_assoc (256*K^2),mul_left_comm
    (256*K^2)] at hp
  have hC := zero_lt_one.trans_le hc
  have he := le_of_mul_le_mul_left hp hC
  apply le_of_sq_le_sq _ (by norm_num)
  rw [div_pow,mul_pow,leg_sq hr.free,leg_sq hr.free,div_le_iff₀ (hr.free.axial_pos _)]
  linarith only [he]

theorem near (ht : Current.BoundedTwist) (D : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (β : Length.Band) (l d : ℕ), 1 ≤ l → l ≤ d → d ≤ D*l →
      (d:ℝ)*m β ≤ 1 →
      1 ≤ B * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) l) := by
  obtain ⟨α,C,ha,_,hc,h⟩ := Power.rows_of_current ht
  refine ⟨C * max 1 (D:ℝ)^2,one_le_mul_of_one_le_of_one_le hc
    (one_le_pow₀ (le_max_left ..)),fun β l d hl hd hD hm => ?_⟩
  have hr := h β β.property d hm
  have hL : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hu : 1 ≤ (d:ℝ)/l := (one_le_div hL).mpr (Nat.cast_le.mpr hd)
  have hv : (d:ℝ)/l ≤ max 1 (D:ℝ) :=
    ((div_le_iff₀ hL).mpr (by exact_mod_cast hD : (d:ℝ) ≤ D*l)).trans (le_max_right ..)
  have hh : ((d:ℝ)/l)^(3/2-α) ≤ max 1 (D:ℝ)^2 := by
    refine (Real.rpow_le_rpow_of_exponent_le hu (by linarith :
      3/2-α ≤ (2:ℝ))).trans ?_
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (zero_le_one.trans hu) hv _
  have he := (hr.harmonic l d hl hd le_rfl).trans
    (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc))
  rw [← mul_div_assoc,le_div_iff₀ (hr.free.amplitude_pos _),one_mul]
  exact (div_le_iff₀ (hr.free.amplitude_pos _)).mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe
