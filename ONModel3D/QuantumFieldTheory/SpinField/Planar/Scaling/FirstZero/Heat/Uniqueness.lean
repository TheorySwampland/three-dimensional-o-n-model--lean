module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Polynomial

/-! Recover the radial profile away from the origin. The spacings
`√(n+1)` give all moments of the unit Gaussian after one copy of that
Gaussian has been absorbed into the integrable density. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {k : ℝ → ℝ}

private theorem weight_moments
    (hz : ∀ r : Spacing, (∫ x : Point 2, k (radius x) * weight r.val x) = 0) (n : ℕ) :
    (∫ x : Point 2, k (radius x) * weight 1 x * (weight 1 x) ^ n) = 0 := by
  let r : Spacing := ⟨Real.sqrt (n + 1 : ℝ), Real.sqrt_pos.mpr (by positivity)⟩
  have he (x : Point 2) : weight 1 x * weight 1 x ^ n = weight r.val x := by
    have hr : r.val ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    unfold weight
    rw [← Real.exp_natCast_mul, ← Real.exp_add, hr]
    congr 1
    ring
  simp_rw [mul_assoc, he]
  exact hz r

/-- A nonzero value has a continuous test in the Gaussian variable
whose product with the density is nonnegative and positive on an open
neighborhood of a point of the prescribed radius. -/
private theorem detecting_test (hc : ContinuousOn k (Set.Ioi 0))
    {s : ℝ} (hs : 0 < s) (hne : k s ≠ 0) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ x : Point 2, 0 ≤ k (radius x) * weight 1 x * f (weight 1 x)) ∧
      0 < volume (Function.support (fun x : Point 2 => k (radius x) * weight 1 x * f (weight 1 x))) := by
  let p : Point 2 := Pi.single 0 s
  have hp : radius p = s := by simp [p, radius, Pi.single_apply, Real.sqrt_sq hs.le]
  let ρ (t : ℝ) := Real.sqrt (-4 * Real.log t)
  have hρ (x : Point 2) : ρ (weight 1 x) = radius x := by
    unfold ρ weight
    rw [Real.log_exp, show -4 * (-(1 ^ 2 * radius x ^ 2) / 4) = radius x ^ 2 by ring,
      Real.sqrt_sq (show 0 ≤ radius x from Real.sqrt_nonneg _)]
  have hr : Tendsto ρ (𝓝 (weight 1 p)) (𝓝 s) := by
    have ht : ContinuousAt ρ (weight 1 p) :=
      ((Real.continuousAt_log (Real.exp_pos _).ne').const_mul (-4)).sqrt
    simpa only [hρ, hp] using ht.tendsto
  have ht : Tendsto (fun t => k (ρ t) * k s) (𝓝 (weight 1 p)) (𝓝 (k s * k s)) :=
    ((hc.continuousAt (Ioi_mem_nhds hs)).tendsto.comp hr).mul_const _
  obtain ⟨δ, hδ, hpos⟩ := Metric.mem_nhds_iff.mp
    (ht.eventually_const_lt (mul_self_pos.mpr hne))
  let f (t : ℝ) := k s * max 0 (δ - dist t (weight 1 p))
  have htest (x : Point 2) (hx : dist (weight 1 x) (weight 1 p) < δ) :
      0 < k (radius x) * weight 1 x * f (weight 1 x) := by
    have hm : 0 < k (ρ (weight 1 x)) * k s := hpos (Metric.mem_ball.mpr hx)
    rw [hρ] at hm
    rw [show k (radius x) * weight 1 x * f (weight 1 x) =
      (k (radius x) * k s) * (weight 1 x * max 0 (δ - dist (weight 1 x) (weight 1 p))) by
        unfold f
        ring]
    exact mul_pos hm (mul_pos (Real.exp_pos _) ((sub_pos.mpr hx).trans_le (le_max_right ..)))
  refine ⟨f, by unfold f; fun_prop, fun x => ?_, ?_⟩
  · rcases lt_or_ge (dist (weight 1 x) (weight 1 p)) δ with hx | hx
    · exact (htest x hx).le
    simp only [f, max_eq_left (sub_nonpos.mpr hx), mul_zero, le_refl]
  · have hw : Continuous (weight 1) := by
      have := Collision.radius_continuous
      unfold weight
      fun_prop
    refine volume.measure_pos_of_mem_nhds (x := p) ?_
    filter_upwards [(hw.tendsto p).eventually (Metric.ball_mem_nhds _ hδ)] with x hx
    exact (htest x (Metric.mem_ball.mp hx)).ne'

theorem weight_unique (hc : ContinuousOn k (Set.Ioi 0))
    (hi : ∀ r : Spacing, Integrable (fun x : Point 2 => k (radius x) * weight r.val x))
    (hz : ∀ r : Spacing, (∫ x : Point 2, k (radius x) * weight r.val x) = 0)
    (s : ℝ) (hs : 0 < s) : k s = 0 := by
  by_contra hne
  obtain ⟨f, hf, hn, hp⟩ := detecting_test hc hs hne
  have hg : Integrable (fun x : Point 2 => k (radius x) * weight 1 x) := hi ⟨1, zero_lt_one⟩
  have ht := (integral_pos_iff_support_of_nonneg hn (test_integrable hg hf)).mpr hp
  exact ht.ne' (test_zero hg (weight_moments hz) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
