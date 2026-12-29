module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror.Gram
import Mathlib.Tactic.Linarith

/-! Bounded readings on the actual outer wall control the absolute
prediction. The smoothed sign is taken at the same mesh before the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Filter MeasureTheory StatisticalMechanics
open scoped Topology

variable {R : Row} {C M y x r a z B : ℝ} {H : Dipole} {Y : Observable}

theorem angle_bound (h : Magnify.Ready R C M) (hC : 0 < C) (G : ℝ → ℝ)
    (hH : H.Inside) (hy : 1 ≤ y) (hx : y ≤ x) (hY : Mode.angle R x Y) :
    |Mode.entry R G H y Y| ≤ C * (C * R.cost G H y y) := by
  have hx' := (zero_le_one.trans hy).trans hx
  have hu := hx.trans (le_mul_of_one_le_left hx' (by norm_num : (1:ℝ) ≤ 64))
  let F := R.prediction G H y (64*x)
  have he : Mode.entry R G H y Y = pairing R.state F Y := by
    refine integral_predict_outer R.β (R.radius (64*x)) (R.probe G H y) Y ?_
    exact fun _ _ => hY.1 fun _ hi => dite_eq_right (Finset.mem_sdiff.mp hi).2
  rw [he,pairing]
  have hi := F.continuous.abs.integrable_of_hasCompactSupport
    (μ := R.state.toMeasure) (.of_compactSpace _)
  refine (abs_integral_le_integral_abs.trans
    (integral_mono (integrable_mul R.state F Y).abs hi (fun σ => ?_))).trans
      (h.full hC G hH hy le_rfl hu)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hY.2 σ)

theorem prediction_bound (hn : 3 ≤ R.n) (G : ℝ → ℝ) (hH : H.Inside)
    (hr : 1 ≤ r) (hx : r ≤ x) (ha : 0 < a) (hz : 0 < z)
    (h : ∀ Y, Mode.angle R x Y → a * |z * Mode.entry R G H r Y| ≤ B) :
    a * (z * fullPrediction R.β (R.radius (64*x)) (R.probe G H r)) ≤ B := by
  have hx' := (zero_le_one.trans hr).trans hx
  have hu := hx.trans (le_mul_of_one_le_left hx' (by norm_num : (1:ℝ) ≤ 64))
  have hd := R.prediction_depends G hH hn hr hu
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (a*z)
  have hc := ht.const_add B
  rw [mul_zero, add_zero] at hc
  apply ge_of_tendsto hc
  refine Eventually.of_forall fun i => ?_
  let t := 1 / ((i:ℝ)+1)
  have hp : 0 < t := by unfold t; positivity
  let Y := score (R.prediction G H r (64*x)) hp
  have hY : Mode.angle R x Y :=
    ⟨fun _ _ he => congrArg (fun u => u / (|u|+t)) (hd he),score_bound _ hp⟩
  have hm := Mirror.read R G H r (64*x) hp
  have hb := h Y hY
  change _ ≤ Mode.entry R G H r Y + t at hm
  change _ ≤ B + a*z*t
  linarith only [mul_le_mul_of_nonneg_left hm (mul_pos ha hz).le,
    mul_le_mul_of_nonneg_left (le_abs_self (z * Mode.entry R G H r Y)) ha.le,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
