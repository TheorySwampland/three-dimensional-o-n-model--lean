module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Repeat

/-! Integrating one set of wave coefficients after the ordinary
path has been chosen. The probability lost on a successful path
does not depend on the number or depth of the trials. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open MeasureTheory
open NonGaussian.Budget (Segment)
open NonGaussian.Height (point screen center center_congr tile measurableSet_first)
open NonGaussian.Height.Normal (Pair law raw cube coeff law_apply)
open NonGaussian.Height.Wave (Space Coeff phi Variation continuous_phi)
open NonGaussian.Bridge (row tested)
open scoped ENNReal

theorem probability_bound {S : Set Coeff} (hs : MeasurableSet S)
    (he : ∃ p : Pair, ∀ q ∈ Metric.ball p (1/10000:ℝ), q ∈ cube ∧ coeff q ∉ S) :
    law S ≤ ENNReal.ofReal (1-probability) := by
  obtain ⟨p,hp⟩ := he
  have h₀ : ENNReal.ofReal probability ≤ law Sᶜ := by
    rw [law_apply hs.compl]
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
      (ENNReal.ofReal_toReal_le.trans ?_)
    refine mul_le_mul_right ?_ _
    rw [← Measure.addHaar_ball_center raw p]
    exact measure_mono (fun q hq => hp q hq)
  refine (ENNReal.add_le_add_iff_right
    (a := ENNReal.ofReal probability) ENNReal.ofReal_ne_top).mp ?_
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr probability_le) probability_pos.le,
    sub_add_cancel,ENNReal.ofReal_one]
  exact (add_le_add le_rfl h₀).trans_eq ((measure_add_measure_compl hs).trans measure_univ)

theorem chance_bound {C : Set Coeff} {r t : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/2))
    (ht : 0 ≤ t) (hu : t ≤ 1) (hc : law C ≤ ENNReal.ofReal (1-t)) :
    ENNReal.ofReal r + ENNReal.ofReal (1-r) * law C ≤ ENNReal.ofReal (1-t/2) := by
  have hr' : 0 ≤ 1-r := by linarith only [hr.2]
  refine (add_le_add le_rfl (mul_le_mul_right hc _)).trans ?_
  rw [← ENNReal.ofReal_mul hr',← ENNReal.ofReal_add hr.1 (mul_nonneg hr' (sub_nonneg.mpr hu))]
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right hr.2 ht])

variable {I : Type} {θ A K r : ℝ} {s : Segment} {n B : ℕ}
    {loc : I → Site} {F : Space → ℝ} {x : Site} {b : I} {L : List (ℕ × ℕ)}

theorem chance_le (hA : 0 ≤ A) (hθ : θ ∈ Set.Ioc (0:ℝ) (1/10000))
    (hF : Variation F s.v (θ/10000)) (hr : r ∈ Set.Icc (0:ℝ) (1/2))
    (hL : ∀ z ∈ L, s.u ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ s.v ∧
      ∃ R, Room (tolerance θ A) K (2^z.1) z.2 B n R)
    (hb : tile s.v (loc b) = tile s.v x) (w : List I) :
    chance loc K A θ r s F b w ≤
      ENNReal.ofReal (1-probability/2) + ENNReal.ofReal (probability/2) *
        miss loc K (unit (fderiv ℝ F (center s.v x))) (tolerance θ A) L b w := by
  let S := {c : Coeff | screen loc K A s (F ∘ phi c θ (2^s.v))
    ‖fderiv ℝ F (center s.v (loc b))‖ (loc b) w}
  change ENNReal.ofReal r + ENNReal.ofReal (1-r) * law S ≤ _
  rw [miss]
  split
  · have ht : 0 ≤ 1-probability/2 := by linarith only [probability_le]
    rw [mul_one,← ENNReal.ofReal_add ht (half_pos probability_pos).le,sub_add_cancel]
    simpa only [sub_zero,zero_div] using chance_bound (C := S) (t := 0) hr
      le_rfl zero_le_one (by simpa using prob_le_one (μ := law) (s := S))
  rename_i h
  push Not at h
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨hu,hz',hv,R,hR⟩ := hL _ hz
  rw [mul_zero,add_zero]
  refine chance_bound hr probability_pos.le probability_le (probability_bound ?_ ?_)
  · have hf (y : Space) : Continuous (fun c : Coeff => F (phi c θ (2^s.v) y)) :=
      hF.diff.continuous.comp ((continuous_phi θ (2^s.v)).comp
        (continuous_id.prodMk (continuous_const (y := y))))
    refine measurableSet_first _ (fun i => ?_) w
    by_cases hi : NonGaussian.Height.enlarged 8 s.v (loc b) (loc i)
    · simp only [hi,true_implies,Function.comp_apply]
      exact measurableSet_le (hf _).measurable ((hf _).measurable.add measurable_const)
    simp [hi]
  rw [← center_congr hb] at he
  exact excludes hA hθ hF hu hz' hv hR he


variable {E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {a : I} {T : Finset I}
    {V W : I → List I → ℝ≥0∞}

theorem row_linear (l m : ℝ≥0∞)
    (h : ∀ b ∈ T, ∀ w, W b w ≤ l + m * V b w) :
    row g q a T W ≤ l * row g q a T (fun _ _ => 1) + m * row g q a T V := by
  rw [row,row,row,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [tested,tested,tested,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun w => ?_
  rw [one_mul,← mul_assoc,← add_mul]
  exact mul_le_mul_left (h b hb w) _

theorem half_discount
    (h : ∀ b ∈ T, ∀ w, W b w ≤ ENNReal.ofReal (1-probability/2) +
      ENNReal.ofReal (probability/2) * V b w)
    (hv : row g q a T V ≤ ENNReal.ofReal (1/2) * row g q a T (fun _ _ => 1)) :
    row g q a T W ≤ ENNReal.ofReal discount * row g q a T (fun _ _ => 1) := by
  refine (row_linear _ _ h).trans ((add_le_add le_rfl (mul_le_mul_right hv _)).trans ?_)
  rw [← mul_assoc,← add_mul,← ENNReal.ofReal_mul (half_pos probability_pos).le,
    ← ENNReal.ofReal_add (by linarith only [probability_le])
      (mul_nonneg (half_pos probability_pos).le (by norm_num)),discount]
  exact le_of_eq (by congr 2; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
