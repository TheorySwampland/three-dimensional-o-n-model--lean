module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial cutoff approaches the full sphere weight. The two
hemisphere cutoffs exhaust this same weight off the mirror plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Critical.Interaction Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open Collision.Mirror (point reflect reflect_apply)
open scoped Topology ContDiff

private def roundCut (d : ℝ) (n : ℕ) (x : Point 2) : ℝ :=
  weight d x * smoothTransition ((n:ℝ) + 1 - radius x ^ 2)

private theorem smooth_roundCut (d : ℝ) (n : ℕ) : ContDiff ℝ ∞ (roundCut d n) :=
  (smooth_weight d).mul (smoothTransition.contDiff.comp (contDiff_const.sub smooth_radius))

private theorem compact_roundCut (d : ℝ) (n : ℕ) : HasCompactSupport (roundCut d n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (n+1 : ℝ)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Collision.norm_le_radius _).trans (le_of_not_gt fun h => hx ?_)
  have hh := sq_nonneg (radius x - 1)
  rw [roundCut, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

def round (d : ℝ) (n : ℕ) : RealTest :=
  (compact_roundCut d n).toSchwartzMap (smooth_roundCut d n)

private theorem round_eval (d : ℝ) (n : ℕ) (x : Point 2) :
    round d n x = weight d x * smoothTransition ((n:ℝ) + 1 - radius x ^ 2) := rfl

theorem round_apply (d : ℝ) (n : ℕ) (x : Point 2) :
    round d n x = weight d x * smoothTransition ((n:ℝ) + 1 - radius x ^ 2) :=
  round_eval d n x

private theorem round_exhaust (d : ℝ) (x : Point 2) :
    ∀ᶠ n in atTop, round d n x = weight d x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (radius x ^ 2)] with n hn
  rw [round_apply, smoothTransition.one_of_one_le (by linarith only [hn]), mul_one]

private theorem reflection_radius (x : Point 2) : radius (point 0 x) = radius x := by
  rw [radius, radius]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0 <;> simp [Collision.Mirror.point_apply, hi]

private theorem reflection_weight (d : ℝ) (x : Point 2) : weight d (point 0 x) = weight d x := by
  rw [weight, weight, reflection_radius]

@[expose] def residual (d : ℝ) (n : ℕ) : RealTest := round d n - (test d n + reflect 0 (test d n))

private theorem residual_exhaust (d : ℝ) {x : Point 2} (hx : x 0 ≠ 0) :
    ∀ᶠ n in atTop, residual d n x = 0 := by
  have he : point 0 x 0 = -(x 0) := by simp [Collision.Mirror.point_apply]
  have hsum : future.indicator (weight d) x + future.indicator (weight d) (point 0 x) =
      weight d x := by
    rcases lt_or_gt_of_ne hx with hx | hx
    · have hp : point 0 x ∈ future := by change 0 < point 0 x 0; rw [he]; exact neg_pos.mpr hx
      have hn : x ∉ future := fun h => hx.not_gt h
      rw [indicator_of_notMem hn, indicator_of_mem hp, zero_add, reflection_weight]
    · have hp : x ∈ future := hx
      have hn : point 0 x ∉ future := by change ¬ 0 < point 0 x 0; rw [he]; exact (neg_neg_of_pos hx).not_gt
      rw [indicator_of_mem hp, indicator_of_notMem hn, add_zero]
  filter_upwards [round_exhaust d x, exhaust d x, exhaust d (point 0 x)] with n hn h₁ h₂
  change round d n x - (test d n x + reflect 0 (test d n) x) = 0
  rw [reflect_apply, hn, h₁, h₂, hsum, sub_self]

private theorem residual_bound (d : ℝ) (n : ℕ) (x : Point 2) :
    ‖residual d n x‖ ≤ 3*weight d x := by
  have hw := (weight_pos d x).le
  have h₀ : 0 ≤ round d n x ∧ round d n x ≤ weight d x := by
    rw [round_apply]
    exact ⟨mul_nonneg hw (smoothTransition.nonneg _),mul_le_of_le_one_right hw (smoothTransition.le_one _)⟩
  have h₁ := (valid d n).2 x
  have h₂ := le_weight d n x
  have h₃ := (valid d n).2 (point 0 x)
  have h₄ := (le_weight d n (point 0 x)).trans_eq (reflection_weight d x)
  change ‖round d n x - (test d n x + reflect 0 (test d n) x)‖ ≤ _
  rw [reflect_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [hw,h₀.1,h₂,h₄],by linarith only [hw,h₀.2,h₁,h₃]⟩

private theorem ae_off_plane : ∀ᵐ x : Point 2, x 0 ≠ 0 := by
  have h := Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) 0 0
  rw [← volume_pi] at h
  rw [ae_iff]
  simpa only [not_not] using h

theorem residual_kernel_limit {Δ : ℝ} (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    Tendsto (fun n : ℕ => ∫ x : Point 2 × Point 2, Collision.powerKernel Δ x.1 x.2 *
      residual (3-Δ) n x.1 * residual (3-Δ) n x.2) atTop (𝓝 0) := by
  let F (n : ℕ) (x : Point 2 × Point 2) :=
    Collision.powerKernel Δ x.1 x.2 * residual (3-Δ) n x.1 * residual (3-Δ) n x.2
  have hf (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hh := (residual (3-Δ) n).continuous.measurable
    unfold F Collision.powerKernel radius
    exact (((Measurable.pow_const (by fun_prop) _).mul (hh.comp measurable_fst)).mul
      (hh.comp measurable_snd)).aestronglyMeasurable
  have hb (n : ℕ) (x : Point 2 × Point 2) : ‖F n x‖ ≤ 9 * envelope Δ x := by
    have hk : 0 ≤ Collision.powerKernel Δ x.1 x.2 := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hg : 0 ≤ 1 + ‖x.1-x.2‖ ^ (-(2*Δ)) := by positivity
    have hw := (weight_pos (3-Δ) x.1).le
    dsimp only [F]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hk]
    refine (mul_le_mul (mul_le_mul (kernel_le hΔ.1 _ _) (residual_bound _ _ _)
      (norm_nonneg _) hg) (residual_bound _ _ _) (norm_nonneg _)
      (mul_nonneg hg (mul_nonneg (by norm_num) hw))).trans_eq ?_
    unfold envelope
    ring
  have hx : ∀ᵐ x : Point 2 × Point 2, x.1 0 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae ae_off_plane
  have hy : ∀ᵐ x : Point 2 × Point 2, x.2 0 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae ae_off_plane
  have hl : ∀ᵐ x : Point 2 × Point 2, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [hx,hy] with x hx hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [residual_exhaust (3-Δ) hx, residual_exhaust (3-Δ) hy] with n hx hy
    simp only [F, hx, hy, mul_zero]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun x => 9 * envelope Δ x) hf ((envelope_integrable hΔ).const_mul 9)
      (fun n => .of_forall (hb n)) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
