module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cap kernel is an approximate identity. For each fixed centre
a small chordal distance implies a small coordinate distance, including
when the other point is free to approach infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Sphere (weight_pos weight_integrable smooth_weight cap cap_mem capMass capMass_pos
  capMass_eq cap_comm localWeight)
open Sphere.Probe (Below product patch)
open QFTInfra.Foundation (radius)

private theorem radius_estimate (x a : P) :
    radius a ^ 2 ≤ 2 * radius x ^ 2 + 2 * radius (x-a) ^ 2 := by
  simp only [radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [Pi.sub_apply]
    linarith only [sq_nonneg (2*x i - a i)]

private theorem small_near (x : P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a : P, cap s x a ≠ 0 → dist a x < δ := by
  let D := 1 + radius x ^ 2 / 2 + δ^2 / 2
  have hD : 0 < D := by unfold D; positivity
  have h : 0 < δ^2 / ((1 + radius x ^ 2 / 4) * D) := by positivity
  filter_upwards [Ioo_mem_nhdsGT h] with s hs
  intro a ha
  by_contra! hxa
  have hρ : δ^2 ≤ radius (x-a)^2 := by
    rw [dist_comm,dist_eq_norm] at hxa
    exact pow_le_pow_left₀ hδ.le (hxa.trans (Collision.norm_le_radius _)) _
  have hd : δ^2 * (1 + radius a ^ 2 / 4) ≤ radius (x-a)^2 * D := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (radius_estimate x a) (sq_nonneg δ),
      mul_le_mul_of_nonneg_right hρ (show 0 ≤ 1 + radius x ^ 2 / 2 by positivity)]
  have hb : δ^2 / ((1 + radius x ^ 2 / 4) * D) ≤ Sphere.chord x a := by
    rw [Sphere.chord,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (1 + radius x ^ 2 / 4) * (δ^2 * (1 + radius a ^ 2 / 4)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 + radius x ^ 2 / 4)).trans_eq
        (by ring)
  exact ha (Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((one_le_div hs.1).mpr (hs.2.le.trans hb))))

theorem Mask.average_limit {f : P → ℝ} (h : Mask f) (x : P) :
    Tendsto (fun s => average s f x) (𝓝[>] 0) (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := half_pos hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (h.continuous.continuousAt (x := x)) _ he
  filter_upwards [small_near x hδ,self_mem_nhdsWithin] with s hn hs
  have hm := capMass_pos (show 0 < s from hs)
  let k (a : P) := Sphere.weight 3 a * cap s x a
  have hi : Integrable k := unit_cap_integrable _ _
  have hk : (∫ a, k a) = capMass s := capMass_eq s x
  have ha (a : P) : |Sphere.weight 3 a * f a * cap s x a - k a * f x| ≤ k a * (ε/2) := by
    rw [mul_right_comm (Sphere.weight 3 a)]
    change |k a * f a - k a * f x| ≤ _
    have hp : 0 ≤ k a := mul_nonneg (weight_pos _ _).le (cap_mem _ _ _).1
    rw [← mul_sub,abs_mul,abs_of_nonneg hp]
    by_cases hz : cap s x a = 0
    · simp only [k,hz,mul_zero,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.dist_eq] using (hd (hn a hz)).le) hp
  rw [Real.dist_eq,average,div_sub' hm.ne',abs_div,abs_of_pos hm,div_lt_iff₀ hm]
  have hK := h.cap_integrable s x
  have hl := (abs_integral_le_integral_abs (f := fun a =>
    Sphere.weight 3 a * f a * cap s x a - k a * f x)).trans
    (integral_mono (hK.sub (hi.mul_const _)).abs (hi.mul_const _) ha)
  rw [integral_sub hK (hi.mul_const _),integral_mul_const,integral_mul_const,hk] at hl
  exact hl.trans_lt (by rw [mul_comm ε]; exact mul_lt_mul_of_pos_left (half_lt_self hε) hm)

theorem Mask.layer_limit {f : P → ℝ} (h : Mask f) (Δ : ℝ) (x : P) :
    Tendsto (fun s => Mean.layer Δ s f x) (𝓝[>] 0) (𝓝 (Sphere.weight (3-Δ) x * f x)) :=
  (h.average_limit x).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean
