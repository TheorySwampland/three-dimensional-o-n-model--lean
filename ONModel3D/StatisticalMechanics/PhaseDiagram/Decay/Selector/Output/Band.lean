module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Shape

/-! Convergence in the mean over an annulus is sufficient for the
two-point function of the double labels. Here both covariances are in
the units of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Backward.Double (band band_norm)
open Tensor (corner point)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {ε : ℝ}

/-- The error in replacing one double covariance by two ordinary pairings. -/
def error (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) (x : Site) : ℝ :=
  |second i j ν n x - 2 * single i j ν n x ^ 2|

theorem error_limit (h : BoundaryState β ν) (hij : i ≠ j) (ha : Ratio.Far.Amplitude i j ν)
    (hf : Chain.IsFree i j ν) (he : Exhausted i j ν) {p : Space} (hp : p ≠ 0) :
    Tendsto (fun n => error i j ν n (corner (2 ^ n) p)) atTop (𝓝 0) := by
  obtain ⟨A, _, hl⟩ := ha
  have h1 := single_limit h hij hf hl hp (Chain.point_corner_limit dyadic p)
  simpa only [error, sub_self, abs_zero] using
    ((second_limit h hij he hl hp).sub ((h1.pow 2).const_mul 2)).abs

theorem error_sum (h : BoundaryState β ν) (hij : i ≠ j) (ha : Ratio.Far.Amplitude i j ν)
    (hf : Chain.IsFree i j ν) (he : Exhausted i j ν) (hu : Steady i j ν)
    (k : ℕ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∑ x ∈ band k n, error i j ν n x ≤ ((2 : ℝ) ^ n) ^ 3 * ε := by
  obtain ⟨B, hB, hb⟩ := band_bound h hij ha hu k
  let T := Metric.closedBall (0 : Space) (2 * 2 ^ k + 2)
  have hT : IsCompact T := isCompact_closedBall _ _
  let F (n : ℕ) (x : Site) := if x ∈ band k n then error i j ν n x else 0
  let G (n : ℕ) (p : Space) := F n (corner (2 ^ n) p)
  have hm (n) : Measurable (G n) := (measurable_of_countable (F n)).comp (Tensor.measurable_corner (2 ^ n))
  let W := T.indicator (fun _ => B + 2 * B ^ 2)
  have hi : Integrable W volume :=
    (continuous_const.continuousOn.integrableOn_compact hT).integrable_indicator hT.measurableSet
  have hdom : ∀ᶠ n in atTop, ∀ p, ‖G n p‖ ≤ W p := by
    filter_upwards [hb] with n hn p
    set x := corner (2 ^ n) p
    by_cases hx : x ∈ band k n
    · have hp : p ∈ T := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := Tensor.norm_corner_le (Nat.two_pow_pos n) p
        have h2 := (band_norm hx).2
        have h3 : (2 : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ 2 := div_le_self two_pos.le (by
          exact_mod_cast Nat.one_le_two_pow (n := n))
        have h4 := norm_sub_norm_le p (point (2 ^ n) x)
        rw [norm_sub_rev] at h4
        linarith
      change ‖if x ∈ band k n then error i j ν n x else 0‖ ≤ _
      rw [ite_eq_left hx, Real.norm_eq_abs, error, abs_abs, show W p = _ from Set.indicator_of_mem hp _]
      obtain ⟨h1, h2⟩ := hn _ hx
      have h3 := pow_le_pow_left₀ (single_nonneg h hij n x) h1 2
      exact abs_le.mpr ⟨by linarith [second_nonneg h hij n x],
        by linarith [sq_nonneg (single i j ν n x), sq_nonneg B]⟩
    · change ‖if x ∈ band k n then error i j ν n x else 0‖ ≤ _
      rw [ite_eq_right hx, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hlim : Tendsto (fun n => ∫ p, G n p) atTop (𝓝 (∫ _ : Space, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence W
      (.of_forall fun n => (hm n).aestronglyMeasurable)
      (hdom.mono fun _ h => .of_forall h) hi ?_
    have h0 : ∀ᵐ p : Space, p ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [h0] with p hp
    refine squeeze_zero_norm (fun n => ?_) (error_limit h hij ha hf he hp)
    simp only [G, F, error, Real.norm_eq_abs]
    split_ifs <;> simp
  rw [integral_zero] at hlim
  filter_upwards [hlim.eventually_le_const hε] with n hn
  have h1 : ∑ x ∈ band k n, error i j ν n x = ∑ x ∈ band k n, F n x :=
    sum_congr rfl fun x hx => (ite_eq_left hx).symm
  rw [h1, Tensor.sum_eq_integral (Nat.two_pow_pos n) (fun z hz => by simp [F, hz]),
    Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
