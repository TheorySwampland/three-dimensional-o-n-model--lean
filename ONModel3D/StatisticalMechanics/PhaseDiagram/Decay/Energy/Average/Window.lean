module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Compare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Uniform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The window integrals of the scale averages converge to that of the limit
kernel, summable/laplacian.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {D : Site → ℝ} {P : ℕ → ℕ → ℝ} {U : Ultrafilter ℕ}

theorem window_radius {x : Point 2} (hx : bump (∑ k, x k^2) ≠ 0) : ∃ k, 1/2 ≤ |x k| := by
  by_contra! h
  have h1 := (bump_support hx).1
  have h2 : ∑ k, x k^2 ≤ 3 * (1/2)^2 := by
    refine (Finset.sum_le_card_nsmul _ _ ((1/2)^2) fun k _ => ?_).trans (by simp)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h k).le 2
  norm_num at h2
  linarith

theorem window_integrable : Integrable fun x : Point 2 => bump (∑ k, x k^2) :=
  (bump_continuous.comp continuous_sq).integrable_of_hasCompactSupport window_compact

theorem Decaying.layer_integrable (h : Decaying D) (i : ℕ) :
    Integrable fun x : Point 2 => layer D (ray x) i * bump (∑ k, x k^2) := by
  refine (h.integrable_prod i).integral_prod_left.congr (Eventually.of_forall fun x => ?_)
  simp only [integral_mul_const]
  rw [layer, intervalIntegral.integral_of_le (pow_le_pow_right₀ (by norm_num) (by omega))]

theorem Decaying.layer_window (h : Decaying D) : ∃ (l : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ i (x : Point 2), |layer D (ray x) i * bump (∑ k, x k^2)| ≤
      C * energy D (i-l) * bump (∑ k, x k^2) := by
  obtain ⟨l,C,hC,hc⟩ := h.layer_size (show (0:ℝ) < 1/2 by norm_num) zero_le_one
  refine ⟨l, C, hC, fun i x => ?_⟩
  rw [abs_mul, abs_of_nonneg (bump_nonneg _)]
  by_cases hx : bump (∑ k, x k^2) = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_right (hc i x _ (window_radius hx) (near_ray x)) (bump_nonneg _)

theorem Decaying.mass_size (h : Decaying D) :
    ∃ (l : ℕ) (C : ℝ), ∀ i, |mass D i| ≤ C * energy D (i-l) := by
  obtain ⟨l,C,-,hc⟩ := h.layer_window
  refine ⟨l, C * ∫ x : Point 2, bump (∑ k, x k^2), fun i => ?_⟩
  refine (norm_integral_le_of_norm_le (window_integrable.const_mul (C * energy D (i-l)))
    (f := fun x : Point 2 => layer D (ray x) i * bump (∑ k, x k^2))
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hc i x))).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- The window integral of the averaged kernel is the average of the window integrals. -/
theorem blend_window (h : Decaying D) (hP : Slow (energy D) P) (n : ℕ) :
    Integrable (fun x : Point 2 => blend D P n x * bump (∑ k, x k^2)) ∧
      ∫ x : Point 2, blend D P n x * bump (∑ k, x k^2) = ratio (energy D) (P n) (mass D) := by
  obtain ⟨l,C,hC,hc⟩ := h.layer_window
  obtain ⟨B,hB0,hB⟩ := h.regular.abs_bound
  let F (i : ℕ) (x : Point 2) : ℝ := P n i * (layer D (ray x) i * bump (∑ k, x k^2))
  have hF i : Integrable (F i) := (h.layer_integrable i).const_mul _
  have hb i x : ‖F i x‖ ≤ P n i * (C * B) * bump (∑ k, x k^2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.nonneg n i), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hc i x).trans ?_) (hP.nonneg n i)
    have := bump_nonneg (∑ k, x k^2)
    have := (le_abs_self _).trans (hB (i-l))
    gcongr
  have hs x : Summable fun i => F i x :=
    Summable.of_norm_bounded (((hP.summable n).mul_right _).mul_right _) fun i => hb i x
  have hsum : Summable fun i => ∫ x, ‖F i x‖ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) (fun i => ?_)
      (((hP.summable n).mul_right (C*B)).mul_right (∫ x : Point 2, bump (∑ k, x k^2)))
    rw [← integral_const_mul]
    exact integral_mono (hF i).norm (window_integrable.const_mul _) (hb i)
  have he x : blend D P n x * bump (∑ k, x k^2) =
      (∑' i, F i x) * (∑' i, P n i * energy D i)⁻¹ := by
    have : ∑' i, F i x = (∑' i, P n i * layer D (ray x) i) * bump (∑ k, x k^2) := by
      rw [← tsum_mul_right]
      exact tsum_congr fun i => (mul_assoc _ _ _).symm
    rw [this, blend, ratio, div_eq_mul_inv]
    ring
  simp only [he]
  have hm : AEStronglyMeasurable (fun x => ∑' i, F i x) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => (hF i).aestronglyMeasurable)
      (Eventually.of_forall fun x => (hs x).hasSum)
  constructor
  · refine Integrable.mul_const ?_ _
    refine (window_integrable.const_mul ((∑' i, P n i) * (C*B))).mono' hm
      (Eventually.of_forall fun x => ?_)
    have h1 := tsum_of_norm_bounded
      (((hP.summable n).mul_right (C*B)).mul_right (bump (∑ k, x k^2))).hasSum fun i => hb i x
    rwa [tsum_mul_right, tsum_mul_right] at h1
  · rw [integral_mul_const, ← integral_tsum_of_summable_integral_norm hF hsum, ratio,
      div_eq_mul_inv]
    congr 1
    exact tsum_congr fun i => integral_const_mul _ _

theorem blow_window (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop) :
    Integrable fun x : Point 2 => blow D P U x * bump (∑ k, x k^2) := by
  refine Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.intro (isCompact_closedBall (0 : Point 2) 2) fun x hx => ?_)
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · have h1 : ∀ᶠ y : Point 2 in 𝓝 x, ∑ k, y k^2 < 1 :=
        continuous_sq.continuousAt.eventually (gt_mem_nhds (by simp [hx]))
      refine (continuousAt_const (y := (0:ℝ))).congr (h1.mono fun y hy => ?_)
      change 0 = blow D P U y * bump (∑ k, y k^2)
      rw [show bump (∑ k, y k^2) = 0 from
        by_contra fun h => hy.not_ge (bump_support h).1, mul_zero]
    · exact ((blow_continuous h hP hU).continuousAt (isOpen_compl_singleton.mem_nhds hx)).mul
        (bump_continuous.comp continuous_sq).continuousAt
  · rw [show bump (∑ k, x k^2) = 0 from by_contra fun h => hx (window_support h), mul_zero]

/-- The averages of the window integrals converge to the window integral of the limit. -/
theorem tendsto_mass (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop) :
    Tendsto (fun n => ratio (energy D) (P n) (mass D)) U
      (𝓝 (∫ x : Point 2, blow D P U x * bump (∑ k, x k^2))) := by
  let S : Set (Point 2) := {x | 1 ≤ ∑ k, x k^2} ∩ Metric.closedBall 0 2
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_sq)
  have hSa x (hx : x ∈ S) : ∃ k, 1/2 ≤ |x k| := by
    by_contra! h
    have h2 : ∑ k, x k^2 ≤ 3 * (1/2)^2 := by
      refine (Finset.sum_le_card_nsmul _ _ ((1/2)^2) fun k _ => ?_).trans (by simp)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h k).le 2
    have h1 : 1 ≤ ∑ k, x k^2 := hx.1
    norm_num at h2
    linarith
  set J := ∫ x : Point 2, bump (∑ k, x k^2)
  have hJ : 0 ≤ J := integral_nonneg fun x => bump_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [blend_uniform h hP hU (by norm_num) hS hSa
    (show 0 < ε/(2*(J+1)) by positivity)] with n hn
  obtain ⟨h1,h2⟩ := blend_window h hP n
  rw [← h2, Real.dist_eq, ← integral_sub h1 (blow_window h hP hU)]
  have h3 := norm_integral_le_of_norm_le (window_integrable.const_mul (ε/(2*(J+1))))
    (f := fun x : Point 2 => blend D P n x * bump (∑ k, x k^2) -
      blow D P U x * bump (∑ k, x k^2)) (Eventually.of_forall fun x => ?_)
  · rw [integral_const_mul] at h3
    refine h3.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    change ε * J < _
    nlinarith
  · rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump_nonneg _)]
    by_cases hx : bump (∑ k, x k^2) = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_right (hn x ⟨(bump_support hx).1, window_support hx⟩)
        (bump_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
