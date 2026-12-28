module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Fourier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Primitive
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Monotonicity of the weighted radial covariance

Taking the zero transverse frequency turns the two-slice inequality
into a decrease of adjacent interval integrals. Their averages converge
to the point values of the weighted kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

namespace Newton

variable {P : FieldLaw 1} {C : ℝ → ℝ} {B t d : ℝ}

theorem transverse_integral (h : Covariance.Radial P C B) (ha : Covariance.Axis C)
    (ht : 0 < t) (hd : 0 ≤ d) :
    Integrable (fun y : Plane => diff C t d ‖y‖) ∧
      (∫ y : Plane, diff C t d ‖y‖) =
        2 * volume.real (Metric.ball (0 : Plane) 1) * ∫ x in t..t+d, weighted C x := by
  obtain ⟨hi, he⟩ := diff_integral h ha ht hd
  rw [integrable_fun_norm_addHaar (volume : Measure Plane) (f := diff C t d),
    integral_fun_norm_addHaar (volume : Measure Plane) (diff C t d)]
  simp only [Plane, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, pow_one,
    smul_eq_mul, two_smul, he, add_mul, two_mul]
  exact ⟨hi, trivial⟩

theorem adjacent (h : Covariance.Radial P C B) (ha : Covariance.Axis C)
    (ht : 0 < t) (hd : 0 ≤ d) :
    (∫ x in t+d..t+d+d, weighted C x) ≤ ∫ x in t..t+d, weighted C x := by
  obtain ⟨hi, ei⟩ := transverse_integral h ha ht hd
  obtain ⟨hj, ej⟩ := transverse_integral h ha (add_pos_of_pos_of_nonneg ht hd) hd
  have hl := second_integral_nonneg h ha ht hd hi hj
  rw [ei, ej] at hl
  have hp : 0 < volume.real (Metric.ball (0 : Plane) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact le_of_mul_le_mul_left hl (mul_pos zero_lt_two hp)

theorem translated (h : Covariance.Radial P C B) (ha : Covariance.Axis C)
    (ht : 0 < t) (hd : 0 ≤ d) (n : ℕ) :
    (∫ x in t+n*d..t+n*d+d, weighted C x) ≤ ∫ x in t..t+d, weighted C x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (adjacent h ha (by positivity : 0 < t+n*d) hd).trans ih

theorem average (h : Covariance.Radial P C B) (ht : 0 < t) :
    Tendsto (fun d : ℝ => d⁻¹ * ∫ x in t..t+d, weighted C x) (𝓝[>] 0)
      (𝓝 (weighted C t)) := by
  have hh := weighted_continuous h
  have hd := intervalIntegral.integral_hasDerivAt_right (weighted_interval h ht ht)
    (hh.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hh.continuousAt (Ioi_mem_nhds ht))
  simpa only [smul_eq_mul, intervalIntegral.integral_same, sub_zero]
    using hd.tendsto_slope_zero_right

theorem weighted_antitone (h : Covariance.Radial P C B) (ha : Covariance.Axis C) :
    AntitoneOn (weighted C) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  let d (n : ℕ) := (y-x) / (n : ℝ)
  have hd : Tendsto d atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hn)
  refine le_of_tendsto_of_tendsto ((average h hy).comp hd) ((average h hx).comp hd) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < d n := div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hn)
  have he : x + n * d n = y := by
    unfold d
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
    ring
  have hh := translated h ha hx hp.le n
  rw [he] at hh
  exact mul_le_mul_of_nonneg_left hh (inv_pos.mpr hp).le

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
