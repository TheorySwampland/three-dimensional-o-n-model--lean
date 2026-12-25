module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Moment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The radial window of summable/laplacian.md. The increments of the truncated
second moment are averages of one smooth nonnegative window over a scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation
open Radial (square cutoff annulus moment moment_increment lap)

/-- The radial cutoff as a function of the square. -/
def shape (s : ℝ) : ℝ := Real.smoothTransition ((4 - s) / 3)

/-- The window of one dilation. -/
def bump (s : ℝ) : ℝ := -2 * s^2 * deriv shape s

theorem shape_contDiff : ContDiff ℝ 2 shape :=
  (Real.smoothTransition.contDiff (n := 2)).comp ((contDiff_const.sub contDiff_id).div_const 3)

theorem shape_derivative (s : ℝ) : HasDerivAt shape (deriv shape s) s :=
  (shape_contDiff.differentiable (by norm_num) s).hasDerivAt

theorem bump_contDiff : ContDiff ℝ 1 bump := by
  have h : ContDiff ℝ 1 (deriv shape) := ContDiff.deriv' (n := 1) (by
    rw [one_add_one_eq_two]; exact shape_contDiff)
  exact (contDiff_const.mul (contDiff_id.pow 2)).mul h

theorem bump_continuous : Continuous bump := bump_contDiff.continuous

theorem shape_antitone : Antitone shape := fun s t h =>
  Real.smoothTransition.monotone (by linarith)

theorem bump_nonneg (s : ℝ) : 0 ≤ bump s := by
  have : deriv shape s ≤ 0 := shape_antitone.deriv_nonpos
  unfold bump
  nlinarith [mul_nonneg (sq_nonneg s) (neg_nonneg.2 this)]

theorem bump_support {s : ℝ} (hs : bump s ≠ 0) : 1 ≤ s ∧ s ≤ 4 := by
  by_contra h
  rw [not_and_or, not_le, not_le] at h
  refine hs ?_
  have : deriv shape s = 0 := by
    rcases h with h | h
    · have he : shape =ᶠ[nhds s] fun _ => 1 := by
        filter_upwards [gt_mem_nhds h] with u hu
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [he.deriv_eq, deriv_const]
    · have he : shape =ᶠ[nhds s] fun _ => 0 := by
        filter_upwards [lt_mem_nhds h] with u hu
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [he.deriv_eq, deriv_const]
  rw [bump, this, mul_zero]

theorem bump_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ s t, |bump s - bump t| ≤ L * |s - t| := by
  have hc : HasCompactSupport bump := HasCompactSupport.intro (isCompact_Icc (a := 1) (b := 4))
    fun s hs => by_contra fun h => hs (bump_support h)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc bump_contDiff one_ne_zero
  exact ⟨L, L.2, fun s t => by simpa [Real.dist_eq] using hL.dist_le_mul s t⟩

theorem exists_bump : ∃ s, bump s ≠ 0 := by
  by_contra! h
  have hd s : deriv shape s = 0 := by
    rcases eq_or_ne s 0 with rfl | hs
    · have he : shape =ᶠ[nhds 0] fun _ => 1 := by
        filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with u hu
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [he.deriv_eq, deriv_const]
    · have := h s
      simpa [bump, hs] using this
  have h1 := is_const_of_deriv_eq_zero (shape_contDiff.differentiable (by norm_num)) hd 1 4
  norm_num [shape] at h1

theorem sq_norm_le (x : Point 2) : ‖x‖^2 ≤ ∑ i, x i^2 := by
  have h : ‖x‖ ≤ Real.sqrt (∑ i, x i^2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun k => Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k))
  calc ‖x‖^2 ≤ Real.sqrt (∑ i, x i^2)^2 := by gcongr
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem continuous_sq : Continuous fun x : Point 2 => ∑ i, x i^2 := by fun_prop

theorem window_support {x : Point 2} (hx : bump (∑ i, x i^2) ≠ 0) :
    x ∈ Metric.closedBall 0 2 := by
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_norm_le x, (bump_support hx).2, norm_nonneg x]

theorem window_compact : HasCompactSupport fun x : Point 2 => bump (∑ i, x i^2) :=
  HasCompactSupport.intro (isCompact_closedBall 0 2)
    fun _ hx => by_contra fun h => hx (window_support h)

/-- The universal mass of the window against the radial kernel. -/
theorem mass_pos : 0 < ∫ x : Point 2, bump (∑ i, x i^2) / Real.sqrt (∑ i, x i^2)^5 := by
  have he : (fun x : Point 2 => bump (∑ i, x i^2) / Real.sqrt (∑ i, x i^2)^5) =
      fun x => bump (∑ i, x i^2) / max 1 (Real.sqrt (∑ i, x i^2))^5 := by
    funext x
    by_cases h : bump (∑ i, x i^2) = 0
    · simp [h]
    · rw [max_eq_right (Real.one_le_sqrt.2 (bump_support h).1)]
  rw [he]
  obtain ⟨s,hs⟩ := exists_bump
  have hs0 : 0 ≤ s := zero_le_one.trans (bump_support hs).1
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := ![Real.sqrt s,0,0])
    ?_ ?_ (fun x => div_nonneg (bump_nonneg _) (by positivity)) ?_
  · exact (bump_continuous.comp continuous_sq).div
      ((continuous_const.max continuous_sq.sqrt).pow 5) fun x => by positivity
  · refine HasCompactSupport.intro (isCompact_closedBall 0 2) fun x hx => ?_
    rw [by_contra fun h => hx (window_support h), zero_div]
  · have : ∑ i, (![Real.sqrt s,0,0] : Point 2) i^2 = s := by
      simp [Fin.sum_univ_succ, Real.sq_sqrt hs0]
    rw [this]
    exact div_ne_zero hs (by positivity)

theorem integral_bump {R : ℝ} (hR : 0 < R) (s : ℝ) :
    ∫ t in R..2*R, t * bump (s/t^2) = s * (shape (s/(2*R)^2) - shape (s/R^2)) := by
  have hpos t (ht : t ∈ Set.uIcc R (2*R)) : 0 < t := by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hR.trans_le ht.1
  rw [mul_sub]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => s * shape (s/t^2))
    (fun t ht => ?_) (ContinuousOn.intervalIntegrable ?_)
  · have ht0 := hpos t ht
    have h1 : HasDerivAt (fun t : ℝ => s/t^2) (-2*s/t^3) t := by
      have := (hasDerivAt_const t s).div (hasDerivAt_pow 2 t) (by positivity)
      convert this using 1
      field_simp
      push_cast
      ring
    have h2 : HasDerivAt (fun t : ℝ => s * shape (s/t^2))
        (s * (deriv shape (s/t^2) * (-2*s/t^3))) t :=
      (HasDerivAt.comp (h₂ := shape) (h := fun t : ℝ => s/t^2) t
        (shape_derivative (s/t^2)) h1).const_mul s
    refine h2.congr_deriv ?_
    unfold bump
    field_simp
  · refine continuousOn_id.mul (bump_continuous.comp_continuousOn
      (continuousOn_const.div (continuousOn_id.pow 2) fun t ht => ?_))
    have := hpos t ht
    positivity

theorem moment_bump (G : Site → ℝ) (j : ℕ) : moment G (j+1) - moment G j =
    ∫ t in (2:ℝ)^j..2^(j+1), t * ∑ x ∈ box (2^(j+2)), lap (lap G) x * bump (square x/t^2) := by
  have hR : (0:ℝ) < 2^j := by positivity
  have hi (x : Site) : IntervalIntegrable (fun t : ℝ => t * bump (square x/t^2)) volume
      (2^j) (2^(j+1)) := by
    refine ContinuousOn.intervalIntegrable (continuousOn_id.mul
      (bump_continuous.comp_continuousOn
        (continuousOn_const.div (continuousOn_id.pow 2) fun t ht => ?_)))
    rw [Set.uIcc_of_le (pow_le_pow_right₀ (by norm_num) (by omega))] at ht
    have := hR.trans_le ht.1
    positivity
  have h1 : (fun t : ℝ => t * ∑ x ∈ box (2^(j+2)), lap (lap G) x * bump (square x/t^2)) =
      fun t => ∑ x ∈ box (2^(j+2)), lap (lap G) x * (t * bump (square x/t^2)) := by
    funext t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [moment_increment, h1, intervalIntegral.integral_finsetSum fun x _ => (hi x).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [intervalIntegral.integral_const_mul, pow_succ, mul_comm ((2:ℝ)^j) 2,
    integral_bump hR]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
