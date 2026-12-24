module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Uniform convergence of exponential series with geometrically bounded
coefficients, and nonvanishing of a limit of entire functions without
zeros in an open set. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Metric
open scoped Topology

theorem series_uniform {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ} {M B : ℝ}
    (hb : ∀ n m, ‖f n m‖ ≤ M * B^n) (hf : ∀ n, Tendsto (f n) atTop (𝓝 (g n)))
    {r : ℝ} (hr : 0 ≤ r) :
    TendstoUniformlyOn (fun m z => ∑' n, z^n / n.factorial * f n m)
      (fun z => ∑' n, z^n / n.factorial * g n) atTop (closedBall 0 r) := by
  let b (n : ℕ) : ℝ := (r * B)^n / n.factorial
  have hs : Summable b := Real.summable_pow_div_factorial _
  have hg (n) : ‖g n‖ ≤ M * B^n := le_of_tendsto (hf n).norm (Eventually.of_forall (hb n))
  have hz {z : ℂ} (hz : z ∈ closedBall 0 r) (n : ℕ) (c : ℂ) :
      ‖z^n / n.factorial * c‖ ≤ r^n / n.factorial * ‖c‖ := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) n)
      (Nat.cast_nonneg _)) (norm_nonneg c)
  have ht (n : ℕ) {c : ℝ} (hc : c ≤ M * B^n) : r^n / n.factorial * c ≤ M * b n := by
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
    simp only [b, mul_pow]
    ring
  have hd (n m : ℕ) : r^n / n.factorial * ‖f n m - g n‖ ≤ 2 * M * b n := by
    have h1 := ht n (hb n m)
    have h2 := ht n (hg n)
    have h3 := mul_le_mul_of_nonneg_left (norm_sub_le (f n m) (g n))
      (show 0 ≤ r^n / (n.factorial : ℝ) by positivity)
    linarith only [h1, h2, h3]
  have hl : Tendsto (fun m => ∑' n, r^n / n.factorial * ‖f n m - g n‖) atTop (𝓝 0) := by
    have hh := tendsto_tsum_of_dominated_convergence
      (f := fun m n => r^n / n.factorial * ‖f n m - g n‖) (g := fun _ => (0 : ℝ))
      (bound := fun n => 2 * M * b n) (𝓕 := atTop) (hs.mul_left _) (fun n => ?_)
      (Eventually.of_forall fun m n => ?_)
    · simpa using hh
    · simpa using ((hf n).sub_const (g n)).norm.const_mul (r^n / (n.factorial : ℝ))
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hd n m
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with m hm z hz'
  have hs₁ : Summable fun n => z^n / n.factorial * f n m := Summable.of_norm_bounded
    (hs.mul_left M) fun n => (hz hz' n _).trans (ht n (hb n m))
  have hs₂ : Summable fun n => z^n / n.factorial * g n := Summable.of_norm_bounded
    (hs.mul_left M) fun n => (hz hz' n _).trans (ht n (hg n))
  have hs₃ : Summable fun n => r^n / n.factorial * ‖f n m - g n‖ := Summable.of_nonneg_of_le
    (fun n => by positivity) (fun n => hd n m) (hs.mul_left _)
  rw [dist_comm, dist_eq_norm, ← hs₁.tsum_sub hs₂]
  refine (tsum_of_norm_bounded hs₃.hasSum fun n => ?_).trans_lt hm
  rw [← mul_sub]
  exact hz hz' n _

/-- A zero inside the open set would be isolated. On a small circle around it the
approximating functions stay away from zero, so their inverses are bounded inside. -/
theorem limit_ne_zero {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ m, Differentiable ℂ (F m))
    (hl : ∀ r : ℝ, 0 ≤ r → TendstoUniformlyOn F f atTop (closedBall 0 r))
    (hn : ∀ᶠ m in atTop, ∀ z ∈ U, F m z ≠ 0) {w z : ℂ} (hw : f w ≠ 0) (hz : z ∈ U) :
    f z ≠ 0 := by
  have hloc : TendstoLocallyUniformlyOn F f atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_univ, Metric.tendstoLocallyUniformly_iff]
    intro ε hε x
    refine ⟨closedBall 0 (‖x‖ + 1), ?_, Metric.tendstoUniformlyOn_iff.mp
      (hl _ (by positivity)) ε hε⟩
    exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one ‖x‖)))
      ball_subset_closedBall
  have hf : Differentiable ℂ f := differentiableOn_univ.mp (hloc.differentiableOn
    (Eventually.of_forall fun m => (hF m).differentiableOn) isOpen_univ)
  intro h0
  have ha : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  rcases (hf.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with he | he
  · exact hw (congrFun (ha.eq_of_eventuallyEq (g := fun _ => (0 : ℂ))
      (fun x _ => analyticAt_const) he) w)
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨ρ, hρ, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hU.mem_nhds hz) he)
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ sphere z ρ, c ≤ ‖f x‖ := by
    obtain ⟨x, hx, hm⟩ := (isCompact_sphere z ρ).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr hρ.le) hf.continuous.norm.continuousOn
    refine ⟨‖f x‖, norm_pos_iff.mpr ((hs (sphere_subset_closedBall hx)).2 ?_), fun y hy => hm hy⟩
    rintro rfl
    exact hρ.ne (by simpa using hx)
  obtain ⟨c, hc, hb⟩ := hc
  have hu := Metric.tendstoUniformlyOn_iff.mp (hl (‖z‖ + ρ) (by positivity)) (c/2) (half_pos hc)
  obtain ⟨m, hm, hd⟩ := (hn.and hu).exists
  have hin {x : ℂ} (hx : x ∈ closedBall z ρ) : x ∈ closedBall (0 : ℂ) (‖z‖ + ρ) := by
    have h1 := mem_closedBall_iff_norm.mp hx
    have h2 := norm_add_le z (x - z)
    rw [add_sub_cancel] at h2
    exact mem_closedBall_zero_iff.mpr (by linarith only [h1, h2])
  have hv (x : ℂ) (hx : x ∈ sphere z ρ) : ‖(F m x)⁻¹‖ ≤ 2 / c := by
    have h1 := hd x (hin (sphere_subset_closedBall hx))
    have h2 := norm_sub_norm_le (f x) (F m x)
    rw [dist_eq_norm] at h1
    have h3 := hb x hx
    have h4 : c / 2 ≤ ‖F m x‖ := by linarith only [h1, h2, h3]
    rw [norm_inv, ← inv_div]
    exact inv_anti₀ (half_pos hc) h4
  have hi : DiffContOnCl ℂ (fun x => (F m x)⁻¹) (ball z ρ) := by
    have hh : DifferentiableOn ℂ (fun x => (F m x)⁻¹) (closedBall z ρ) :=
      (hF m).differentiableOn.fun_inv fun x hx => hm x (hs hx).1
    exact hh.diffContOnCl_ball subset_rfl
  have hx := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hi
    (fun x hx => hv x (by rwa [frontier_ball z hρ.ne'] at hx)) (subset_closure (mem_ball_self hρ))
  have h1 := hd z (hin (mem_closedBall_self hρ.le))
  rw [h0, dist_zero_left] at h1
  have hp : 0 < ‖F m z‖ := norm_pos_iff.mpr (hm z hz)
  rw [norm_inv, ← inv_div, inv_le_inv₀ hp (half_pos hc)] at hx
  exact h1.not_ge hx

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
