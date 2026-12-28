module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Localizing a variation in the angular variable. Only continuity of
the linear term at one angle and a local upper bound on its quadratic
cost enter the averaging argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set Metric
open scoped Topology Real

variable {d : ℝ → ℝ → ℝ} {b A : ℝ → ℝ} {p : ℝ}

private theorem sign_control (h : ContinuousAt A p) :
    ∀ᶠ c in 𝓝 p, ∀ u : ℝ, 0 < u * A p → u * A p ≤ 2 * u * A c := by
  rcases lt_trichotomy 0 (A p) with hp | hp | hp
  · filter_upwards [h.tendsto.eventually_const_lt (half_lt_self hp)] with c hc u hu
    have hu' := pos_of_mul_pos_left hu hp.le
    nlinarith only [mul_pos hu' (sub_pos.mpr hc)]
  · exact Eventually.of_forall fun c u hu => by rw [← hp, mul_zero] at hu; exact (lt_irrefl _ hu).elim
  filter_upwards [h.tendsto.eventually_lt_const (show A p < A p / 2 by linarith)] with c hc u hu
  have hu' : u < 0 := lt_of_not_ge fun hn => hu.not_ge (mul_nonpos_of_nonneg_of_nonpos hn hp.le)
  nlinarith only [mul_neg_of_neg_of_pos hu' (sub_pos.mpr hc)]

/-- A single fixed-angle variation, with the original quadratic cost
inflated by the reciprocal mass of its neighborhood. -/
theorem local_coefficient (hu : UpperTest d) (hf : Floor d) (hi : Integrable b angle)
    (hbase : ∀ c ∈ Ioo (0 : ℝ) 1, Below d c ((0 - b c) / (2 * π)))
    (hp : p ∈ Ioo (0 : ℝ) 1) (ha : ContinuousAt A p) {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ᶠ c in 𝓝 p, ∀ u : ℝ, Below d c ((2 * u * A c - u ^ 2 * C - b c) / (2 * π))) :
    A p ∈ coefficients d (∫ c, b c ∂angle) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp ((sign_control ha).and hl)
  let U := ball p r
  let z := angle.real U
  have hz : 0 < z := ENNReal.toReal_pos (angle_pos hp (ball_mem_nhds p hr)).ne'
    (measure_ne_top _ _)
  refine ⟨4 * C / z, by positivity, ?_⟩
  intro u t ht
  let L := 2 * u * A p - u ^ 2 * (4 * C / z)
  let G : ℝ → ℝ := U.indicator (fun _ => L / z)
  let H := fun c => (G c - b c) / (2 * π)
  have hG : Integrable G angle := (integrable_const _).indicator measurableSet_ball
  have he : (∫ c, G c ∂angle) = L := by
    unfold G U
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
    exact mul_div_cancel₀ L hz.ne'
  have ht' : t < ∫ c, H c ∂angle := by
    unfold H
    rw [integral_div, integral_sub hG hi, he]
    exact ht
  refine (hf.integral hu ((hG.sub hi).div_const _) ?_ ht').frequently.mono (fun _ hh => hh.le)
  intro c hc
  by_cases hm : c ∈ U
  · obtain ⟨hs, hl'⟩ := h hm
    by_cases hs' : 0 < u * A p
    · refine (hl' (2 * u / z)).mono (div_le_div_of_nonneg_right
        (sub_le_sub ?_ le_rfl) (by positivity))
      rw [show G c = _ from indicator_of_mem hm _]
      unfold L
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hs u hs')) hz.le]
    refine (hbase c hc).mono (div_le_div_of_nonneg_right (sub_le_sub ?_ le_rfl) (by positivity))
    rw [show G c = _ from indicator_of_mem hm _]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((by linarith only [not_lt.mp hs'] : 2 * u * A p ≤ 0).trans
        (by positivity))) hz.le
  have hg : G c = 0 := indicator_of_notMem hm _
  change Below d c ((G c - b c) / (2 * π))
  rw [hg]
  exact hbase c hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
