module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Two disjoint windows near the right endpoint give a positive diagonal
quadratic form. The three matrix entries converge under uniform polynomial
approximation, so one pair of approximants works for all coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Filter MeasureTheory Set
open scoped Topology

private def entry (μ : Measure ℝ) (c : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ x, (x - c) * (f x * g x) ∂μ

private def window (a b x : ℝ) : ℝ := max (x - a) 0 * max (b - x) 0

private theorem continuous_window (a b : ℝ) : Continuous (window a b) :=
  ((continuous_id'.sub continuous_const).max continuous_const).mul
    ((continuous_const.sub continuous_id').max continuous_const)

private theorem window_eq_zero {a b x : ℝ} (hx : x ≤ a ∨ b ≤ x) : window a b x = 0 := by
  rcases hx with h | h
  · rw [window, max_eq_right (sub_nonpos.mpr h), zero_mul]
  · rw [window, max_eq_right (sub_nonpos.mpr h), mul_zero]

private structure Approx (f : ℝ → ℝ) (A : ℕ → Polynomial ℝ) : Prop where
  bound : ∀ n, ∀ x ∈ Icc (-1 : ℝ) 1, ‖(A n).eval x‖ ≤ 1 + ‖f x‖
  limit : ∀ x ∈ Icc (-1 : ℝ) 1, Tendsto (fun n => (A n).eval x) atTop (𝓝 (f x))

private theorem exists_approx {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ A : ℕ → Polynomial ℝ, Approx f A := by
  choose A hA using fun n : ℕ => exists_polynomial_near_of_continuousOn (-1) 1 f
    hf.continuousOn (1 / (n + 1 : ℝ)) (by positivity)
  refine ⟨A, ?_, ?_⟩
  · intro n x hx
    refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
    rw [Real.norm_eq_abs]
    exact (hA n x hx).le.trans (div_le_self zero_le_one (by simp))
  · intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact (hA n x hx).trans hn

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem integrable_interval (hs : ∀ᵐ x ∂μ, x ∈ Icc (-1) 1)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

private theorem tendsto_entry (hs : ∀ᵐ x ∂μ, x ∈ Icc (-1) 1) (c : ℝ)
    {f g : ℝ → ℝ} {A B : ℕ → Polynomial ℝ} (hf : Continuous f) (hg : Continuous g)
    (ha : Approx f A) (hb : Approx g B) :
    Tendsto (fun n => entry μ c (fun x => (A n).eval x) (fun x => (B n).eval x)) atTop
      (𝓝 (entry μ c f g)) := by
  unfold entry
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖x - c‖ * ((1 + ‖f x‖) * (1 + ‖g x‖))) ?_ ?_ ?_ ?_
  · exact fun n => ((continuous_id'.sub continuous_const).mul
      ((A n).continuous.mul (B n).continuous)).aestronglyMeasurable
  · exact integrable_interval hs ((continuous_id'.sub continuous_const).norm.mul
      ((continuous_const.add hf.norm).mul (continuous_const.add hg.norm)))
  · intro n
    filter_upwards [hs] with x hx
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha.bound n x hx) (hb.bound n x hx)
      (norm_nonneg _) (by positivity)) (norm_nonneg _)
  · filter_upwards [hs] with x hx
    exact tendsto_const_nhds.mul ((ha.limit x hx).mul (hb.limit x hx))

private theorem entry_window_pos (hs : ∀ᵐ x ∂μ, x ∈ Icc (-1) 1)
    {a b c : ℝ} (hca : c ≤ a) (hp : 0 < μ (Ioo a b)) :
    0 < entry μ c (window a b) (window a b) := by
  have hw := continuous_window a b
  unfold entry
  refine (integral_pos_iff_support_of_nonneg ?_ (integrable_interval hs
    ((continuous_id'.sub continuous_const).mul (hw.mul hw)))).mpr ?_
  · intro x
    change 0 ≤ (x - c) * (window a b x * window a b x)
    rcases le_total x a with h | h
    · rw [window_eq_zero (.inl h), zero_mul, mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (hca.trans h)) (mul_self_nonneg _)
  · refine hp.trans_le (measure_mono ?_)
    intro x hx
    have h : 0 < window a b x :=
      mul_pos ((sub_pos.mpr hx.1).trans_le (le_max_left _ _))
        ((sub_pos.mpr hx.2).trans_le (le_max_left _ _))
    exact (mul_pos (sub_pos.mpr (hca.trans_lt hx.1)) (mul_pos h h)).ne'

private theorem quadratic_pos {p q r a b : ℝ} (hp : 0 < p) (hd : q^2 < p * r)
    (hab : a ≠ 0 ∨ b ≠ 0) : 0 < a^2 * p + (2 * a * b) * q + b^2 * r := by
  by_cases hb : b = 0
  · simpa only [hb, mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)] using
      mul_pos (sq_pos_of_ne_zero (hab.resolve_right (not_not.mpr hb))) hp
  apply pos_of_mul_pos_left _ hp.le
  rw [show (a^2 * p + (2 * a * b) * q + b^2 * r) * p =
    (a * p + b * q)^2 + b^2 * (p * r - q^2) by ring]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hb) (sub_pos.mpr hd))

private theorem integral_combination_pos (hs : ∀ᵐ x ∂μ, x ∈ Icc (-1) 1)
    {c : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : 0 < entry μ c f f) (hd : (entry μ c f g)^2 < entry μ c f f * entry μ c g g)
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < ∫ x, (x - c) * (a * f x + b * g x)^2 ∂μ := by
  have he : (fun x => (x - c) * (a * f x + b * g x)^2) =
      fun x => a^2 * ((x - c) * (f x * f x)) + (2 * a * b) * ((x - c) * (f x * g x)) +
        b^2 * ((x - c) * (g x * g x)) := by
    funext x
    ring
  have hc : Continuous (fun x => x - c) := continuous_id'.sub continuous_const
  have hff := (integrable_interval hs (hc.mul (hf.mul hf))).const_mul (a^2)
  have hfg := (integrable_interval hs (hc.mul (hf.mul hg))).const_mul (2 * a * b)
  have hgg := (integrable_interval hs (hc.mul (hg.mul hg))).const_mul (b^2)
  have hsum := integral_add (hff.add hfg) hgg
  have hpair := integral_add hff hfg
  simp only [Pi.add_apply, Pi.mul_apply] at hsum hpair
  rw [he, hsum, hpair]
  simp only [integral_const_mul]
  exact quadratic_pos hp hd hab

/-- Two polynomial trial functions with Rayleigh quotient strictly above
`c` for every nontrivial linear combination. -/
theorem exists_rayleigh_pair (hs : ∀ᵐ x ∂μ, x ∈ Icc (-1) 1)
    (hp : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → 0 < μ (Ioo a b))
    {c : ℝ} (hc : c < 1) :
    ∃ A B : Polynomial ℝ, ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < ∫ x, (x - c) * (a * A.eval x + b * B.eval x)^2 ∂μ := by
  have hcut : max (-1) ((1 + c) / 2) < (1 : ℝ) := max_lt (by norm_num) (by linarith)
  obtain ⟨u, hu, hu1⟩ := exists_between hcut
  obtain ⟨v, huv, hv1⟩ := exists_between hu1
  obtain ⟨w, hvw, hw1⟩ := exists_between hv1
  obtain ⟨z, hwz, hz1⟩ := exists_between hw1
  have hcu : c ≤ u := by linarith only [hc, (max_lt_iff.mp hu).2]
  have hmu := (max_lt_iff.mp hu).1.le
  have huw := huv.trans hvw
  have hf := continuous_window u v
  have hg := continuous_window w z
  have hff := entry_window_pos hs hcu (hp u v hmu huv hv1.le)
  have hgg := entry_window_pos hs (hcu.trans huw.le) (hp w z (hmu.trans huw.le) hwz hz1.le)
  have hfg : entry μ c (window u v) (window w z) = 0 := by
    have h (x : ℝ) : window u v x * window w z x = 0 := by
      rcases le_total v x with hx | hx
      · rw [window_eq_zero (.inr hx), zero_mul]
      · rw [window_eq_zero (.inl (hx.trans hvw.le)), mul_zero]
    simp only [entry, h, mul_zero, integral_zero]
  obtain ⟨A, hA⟩ := exists_approx hf
  obtain ⟨B, hB⟩ := exists_approx hg
  have hAA := tendsto_entry hs c hf hf hA hA
  have hAB := tendsto_entry hs c hf hg hA hB
  have hBB := tendsto_entry hs c hg hg hB hB
  have hdet := (hAB.pow 2).eventually_lt (hAA.mul hBB)
    (by rw [hfg, zero_pow (by decide : 2 ≠ 0)]; exact mul_pos hff hgg)
  obtain ⟨n, hn, hd⟩ := ((hAA.eventually (lt_mem_nhds hff)).and hdet).exists
  exact ⟨A n, B n, integral_combination_pos hs (A n).continuous (B n).continuous hn hd⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
