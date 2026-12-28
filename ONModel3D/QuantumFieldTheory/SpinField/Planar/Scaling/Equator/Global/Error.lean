module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Result
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! The total error of a real-time equation on an inner interval.
The two outer boundaries may move independently. Only the margins
and the initial inner time have to tend to infinity. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open MeasureTheory Selection.Speed Real
open Peak (amplitude sigma boundary)

variable {X E : Type*} [NormedAddCommGroup E] {K : Set X} {S : ℝ → X → X} {m : X → ℝ}
  {b : ℝ → ℝ} {t₀ η β : ℝ}

namespace Global

private theorem integral_interval_le {f : ℝ → ℝ} {p q : ℝ}
    (h : IntegrableOn f (Ioi p)) (hf : ∀ t, 0 ≤ f t) :
    (∫ t in Ioc p q, f t) ≤ ∫ t in Ioi p, f t :=
  setIntegral_mono_set h (ae_of_all _ hf) (ae_of_all _ fun _ ht => ht.1)

private theorem total_bound {A B : ℝ → ℝ} {L R p q C : ℝ} {z : ℝ → E}
    (hA : IntegrableOn A (Ioi p)) (hA' : ∀ t, 0 ≤ A t)
    (hB : ∀ x, IntegrableOn B (Ioi x)) (hB' : ∀ t, 0 ≤ B t) (hcont : Continuous B)
    (hC : 0 ≤ C) (hpq : p ≤ q) (hm : AEStronglyMeasurable z (volume.restrict (Ioc p q)))
    (hz : ∀ t ∈ Ioc p q, ‖z t‖ ≤ C * (A t + B (t - L) + B (R - t))) :
    IntegrableOn z (Ioc p q) ∧
      (∫ t in Ioc p q, ‖z t‖) ≤ C * ((∫ t in Ioi p, A t) +
        (∫ t in Ioi (p - L), B t) + (∫ t in Ioi (R - q), B t)) := by
  have ha : IntegrableOn A (Ioc p q) := hA.mono_set fun _ ht => ht.1
  have hl : IntegrableOn (fun t => B (t - L)) (Ioc p q) :=
    (hcont.comp (continuous_id.sub continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hr : IntegrableOn (fun t => B (R - t)) (Ioc p q) :=
    (hcont.comp (continuous_const.sub continuous_id)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hu : IntegrableOn (fun t => C * (A t + B (t - L) + B (R - t))) (Ioc p q) :=
    ((ha.add hl).add hr).const_mul C
  have hi : IntegrableOn z (Ioc p q) :=
    Integrable.mono' hu hm (ae_restrict_of_forall_mem measurableSet_Ioc hz)
  refine ⟨hi, (setIntegral_mono_on hi.norm hu measurableSet_Ioc hz).trans ?_⟩
  have hal : IntegrableOn (fun t => A t + B (t - L)) (Ioc p q) := ha.add hl
  rw [integral_const_mul, integral_add hal hr, integral_add ha hl]
  apply mul_le_mul_of_nonneg_left _ hC
  refine add_le_add (add_le_add (integral_interval_le hA hA') ?_) ?_
  · rw [← intervalIntegral.integral_of_le hpq, intervalIntegral.integral_comp_sub_right B,
      intervalIntegral.integral_of_le (sub_le_sub hpq (le_refl L))]
    exact integral_interval_le (hB _) hB'
  · rw [← intervalIntegral.integral_of_le hpq, intervalIntegral.integral_comp_sub_left B,
      intervalIntegral.integral_of_le (sub_le_sub_left hpq R)]
    exact integral_interval_le (hB _) hB'

private theorem amplitude_sq_le (hη : 0 < η) {L R t : ℝ}
    (ht : 0 ≤ t) (hl : L ≤ t) (hr : t ≤ R) :
    amplitude b t₀ β η L R t ^ 2 ≤ 4 * ((exponential b t₀ η t ^ 2 + error β t) +
      exp (-η * (t - L)) + exp (-η * (R - t))) := by
  have hs {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ 1) : x ^ 2 ≤ x := by
    rw [sq]
    exact mul_le_of_le_one_right ha hb
  have he := hs (error_pos β t).le (error_le_one ht β)
  have hb := hs (show 0 ≤ boundary η L R t from (exp_pos _).le)
    (Peak.boundary_le_one hη.le hl hr)
  have hu : boundary η L R t ≤ exp (-η * (t - L)) + exp (-η * (R - t)) := by
    unfold boundary
    rcases le_total (t - L) (R - t) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (exp_pos _).le
  unfold amplitude sigma
  nlinarith only [he, hb, hu, sq_nonneg (exponential b t₀ η t),
    sq_nonneg (exponential b t₀ η t - (error β t + boundary η L R t)),
    sq_nonneg (error β t - boundary η L R t)]

/-- A quadratic residual has vanishing total norm, even for intervals
of unbounded length. The residual may depend on both outer endpoints
and need only be measurable on the actual inner interval. -/
theorem tendsto_error_integral (h : Global K S m b t₀)
    (hη : 0 < η) (hβ : 0 < β) {L R p q : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hp : Tendsto p atTop atTop) (hpq : ∀ᶠ i in atTop, p i ≤ q i)
    (hL : Tendsto (fun i => p i - L i) atTop atTop)
    (hR : Tendsto (fun i => R i - q i) atTop atTop)
    {z : ℕ → ℝ → E}
    (hm : ∀ᶠ i in atTop, AEStronglyMeasurable (z i) (volume.restrict (Ioc (p i) (q i))))
    (hz : ∀ᶠ i in atTop, ∀ t ∈ Ioc (p i) (q i),
      ‖z i t‖ ≤ C * amplitude b t₀ β η (L i) (R i) t ^ 2) :
    (∀ᶠ i in atTop, IntegrableOn (z i) (Ioc (p i) (q i))) ∧
      Tendsto (fun i => ∫ t in Ioc (p i) (q i), ‖z i t‖) atTop (𝓝 0) := by
  let A t := exponential b t₀ η t ^ 2 + error β t
  let B (x : ℝ) := exp (-η * x)
  have he : IntegrableOn (error β) (Ioi 0) := by
    change IntegrableOn (fun x : ℝ => exp (-(x ^ β))) (Ioi 0)
    simpa only [Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_exp_neg_rpow (s := 0) (by norm_num) hβ
  have ht := (((tendsto_integral_Ioi_zero (μ := volume) (f := A) hp).add
    (tendsto_integral_Ioi_zero (μ := volume) (f := B) hL)).add
    (tendsto_integral_Ioi_zero (μ := volume) (f := B) hR)).const_mul (C * 4)
  simp only [add_zero, mul_zero] at ht
  have hu : ∀ᶠ i in atTop, IntegrableOn (z i) (Ioc (p i) (q i)) ∧
      (∫ t in Ioc (p i) (q i), ‖z i t‖) ≤ (C * 4) * ((∫ t in Ioi (p i), A t) +
        (∫ t in Ioi (p i - L i), B t) + (∫ t in Ioi (R i - q i), B t)) := by
    filter_upwards [hp.eventually_ge_atTop t₀, hp.eventually_ge_atTop 0,
      hL.eventually_ge_atTop 0, hR.eventually_ge_atTop 0, hpq, hm, hz]
      with i hi hi' hl hr hpq' hm' hz'
    have ha : IntegrableOn A (Ioi (p i)) := ((h.square η hη).mono_set (Ioi_subset_Ioi hi)).add
      (he.mono_set (Ioi_subset_Ioi hi'))
    refine total_bound ha (fun t => add_nonneg (sq_nonneg _) (error_pos _ _).le)
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη)) (fun t => (exp_pos _).le)
      (by unfold B; fun_prop) (mul_nonneg hC (by norm_num)) hpq' hm' ?_
    intro t ht'
    rw [mul_assoc]
    exact (hz' t ht').trans (mul_le_mul_of_nonneg_left
      (amplitude_sq_le hη (hi'.trans ht'.1.le) ((sub_nonneg.mp hl).trans ht'.1.le)
        (ht'.2.trans (sub_nonneg.mp hr))) hC)
  exact ⟨hu.mono fun _ hi => hi.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    (hu.mono fun _ hi => hi.2)⟩

/-- Integrate a perturbed motion law on the moving interval. The
main term only needs to be integrable on each individual interval. -/
theorem tendsto_motion_error [NormedSpace ℝ E] [CompleteSpace E]
    (h : Global K S m b t₀) (hη : 0 < η) (hβ : 0 < β)
    {L R p q : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hp : Tendsto p atTop atTop) (hpq : ∀ᶠ i in atTop, p i ≤ q i)
    (hL : Tendsto (fun i => p i - L i) atTop atTop)
    (hR : Tendsto (fun i => R i - q i) atTop atTop)
    {x f z : ℕ → ℝ → E}
    (hx : ∀ᶠ i in atTop, ContinuousOn (x i) (Icc (p i) (q i)))
    (hd : ∀ᶠ i in atTop, ∀ t ∈ Ioo (p i) (q i), HasDerivAt (x i) (f i t + z i t) t)
    (hf : ∀ᶠ i in atTop, IntegrableOn (f i) (Ioc (p i) (q i)))
    (hm : ∀ᶠ i in atTop, AEStronglyMeasurable (z i) (volume.restrict (Ioc (p i) (q i))))
    (hz : ∀ᶠ i in atTop, ∀ t ∈ Ioc (p i) (q i),
      ‖z i t‖ ≤ C * amplitude b t₀ β η (L i) (R i) t ^ 2) :
    Tendsto (fun i => x i (q i) - x i (p i) - ∫ t in Ioc (p i) (q i), f i t)
      atTop (𝓝 0) := by
  obtain ⟨hi, ht⟩ := h.tendsto_error_integral hη hβ hC hp hpq hL hR hm hz
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hpq, hx, hd, hf, hi] with i hpq' hx' hd' hf' hi'
  have ha : IntervalIntegrable (fun t => f i t + z i t) volume (p i) (q i) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq').mpr (hf'.add hi')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq' hx' hd' ha
  rw [intervalIntegral.integral_of_le hpq', integral_add hf' hi'] at he
  rw [← he, add_sub_cancel_left]
  exact norm_integral_le_integral_norm _

end Global

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
