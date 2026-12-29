module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform factorial bounds on a real interval give the actual
power series of the observable at zero. Its terms and the Lagrange
remainder have the same geometric majorant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter Set
open scoped Topology ContDiff

theorem analytic_of_factorial {f : ℝ → ℝ} {A B r : ℝ}
    (hA : 0 < A) (_hB : 0 ≤ B) (hr : 0 < r)
    (hd : ∀ n : ℕ, ∀ t ∈ Metric.ball (0:ℝ) r, DifferentiableAt ℝ (iteratedDeriv n f) t)
    (hb : ∀ n : ℕ, ∀ t ∈ Metric.ball (0:ℝ) r,
      ‖iteratedDeriv n f t‖ ≤ B * A^n * n.factorial) :
    AnalyticAt ℝ f 0 := by
  have hc : ContDiffOn ℝ ∞ f (Metric.ball (0:ℝ) r) := by
    refine contDiffOn_of_differentiableOn_deriv (n := ⊤) fun m _ =>
      DifferentiableOn.congr (f := iteratedDeriv m f)
        (fun t ht => (hd m t ht).differentiableWithinAt) (iteratedDerivWithin_of_isOpen
          Metric.isOpen_ball)
  let c (k : ℕ) := iteratedDeriv k f 0 / (k.factorial:ℝ)
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (c k)
  have hp (k : ℕ) : p.coeff k = c k := by simp [p,FormalMultilinearSeries.coeff]
  refine ⟨p,hasFPowerSeriesAt_iff.mpr ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr,
    Metric.ball_mem_nhds (0:ℝ) (inv_pos.mpr hA)] with t ht hA'
  rw [zero_add]
  simp only [hp,smul_eq_mul]
  have h₀ := Metric.mem_ball_self hr (x := (0:ℝ))
  have hd' : ‖t‖ * A < 1 := by
    rw [Metric.mem_ball,dist_zero_right,← one_div] at hA'
    exact (lt_div_iff₀ hA).mp hA'
  have hbound (k : ℕ) (y : ℝ) (hy : y ∈ Metric.ball (0:ℝ) r) :
      ‖iteratedDeriv k f y * t^k / (k.factorial:ℝ)‖ ≤ B * (‖t‖ * A)^k := by
    rw [norm_div,norm_mul,norm_pow,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ k.factorial)]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb k y hy) (pow_nonneg (norm_nonneg t) k)) (by positivity)).trans_eq ?_
    rw [mul_pow]
    field_simp
  have hsum : Summable (fun k => ‖t^k * c k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => ?_) ((summable_geometric_of_lt_one (by positivity) hd').mul_left B)
    rw [show t^k * c k = iteratedDeriv k f 0 * t^k / (k.factorial:ℝ) by
      unfold c; ring]
    exact hbound k 0 h₀
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum,← tendsto_add_atTop_iff_nat 1,
    tendsto_iff_norm_sub_tendsto_zero]
  have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd').mul_const
    (B * (‖t‖ * A))
  rw [zero_mul] at hgeo
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hgeo
  change ‖(∑ k ∈ Finset.range (n+1), t^k * c k) - f t‖ ≤ (‖t‖ * A)^n * (B * (‖t‖ * A))
  by_cases hz : 0 = t
  · subst t
    simp [c,Finset.sum_range_succ']
  have hi : (Set.uIcc 0 t) ⊆ Metric.ball (0:ℝ) r := by
    rw [← segment_eq_uIcc]
    exact (convex_ball _ _).segment_subset h₀ ht
  have hn : ContDiffOn ℝ (n + 1) f (Set.uIcc 0 t) :=
    (hc.of_le (by simp)).mono hi
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hz hn
  have htay : taylorWithinEval f n (Set.uIcc 0 t) 0 t = ∑ k ∈ Finset.range (n+1), t^k * c k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hz)
      ((hc.contDiffAt (Metric.ball_mem_nhds _ hr)).of_le (by simp)) (left_mem_uIcc),
      sub_zero,smul_eq_mul]
    unfold c
    ring
  rw [norm_sub_rev,← htay,he,sub_zero,mul_left_comm,← pow_succ]
  exact hbound _ y (hi (uIoo_subset_uIcc_self hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
