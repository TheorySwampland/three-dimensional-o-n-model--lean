module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Average
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The weights of the local averages keep a fixed total mass. When the symbol is
nearly constant on their support, the average is nearly that constant times the
mass. Smooth profiles exist in every small ball around a unit momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open MeasureTheory SchwartzMap
open QuantumFieldTheory.SpinField.OrderedPhase

/-- The total mass of the weight of a profile. -/
def mass (φ : 𝓢(Space, ℂ)) : ℝ := ∫ p, ‖φ p‖ ^ 2

theorem exists_profile (ω : Space) {r : ℝ} (hr : 0 < r) :
    ∃ φ : 𝓢(Space, ℂ), 0 < mass φ ∧ ∀ p, φ p ≠ 0 → ‖p - ω‖ < r := by
  let b : ContDiffBump ω := ⟨r/2, r, by positivity, by linarith⟩
  have hc : HasCompactSupport fun p => (b p : ℂ) :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let φ : 𝓢(Space, ℂ) := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hφ (p : Space) : φ p = (b p : ℂ) := rfl
  refine ⟨φ, ?_, fun p hp => ?_⟩
  · refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := ω)
      (φ.continuous.norm.pow 2) ?_ (fun _ => by positivity) ?_
    · exact hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    · rw [hφ, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      simp
  · have hs : p ∈ Function.support b := fun h => hp (by rw [hφ, h, Complex.ofReal_zero])
    rwa [b.support_eq, mem_ball_iff_norm] at hs

theorem fits_of_le {ω : Space} (hω : ‖ω‖ = 1) {r : ℝ} (hr : r ≤ 1) {φ : 𝓢(Space, ℂ)}
    (hφ : ∀ p, φ p ≠ 0 → ‖p - ω‖ < r) {R : Scale} (hR : 4 ≤ R.val) : Fits R φ := by
  rintro t ⟨i, hi⟩
  by_contra hn
  have h := hφ _ hn
  have hb : ‖WithLp.toLp 2 (R.val • t)‖ < 2 := by
    have := norm_le_norm_add_norm_sub' (WithLp.toLp 2 (R.val • t)) ω
    linarith
  have hc := PiLp.norm_apply_le (WithLp.toLp 2 (R.val • t)) i
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0:ℝ) < R.val from R.property)] at hc
  nlinarith

theorem eventually_fits {ω : Space} (hω : ‖ω‖ = 1) {r : ℝ} (hr : r ≤ 1) {φ : 𝓢(Space, ℂ)}
    (hφ : ∀ p, φ p ≠ 0 → ‖p - ω‖ < r) : ∀ᶠ R : Scale in Filter.atTop, Fits R φ :=
  ((Filter.tendsto_Ioi_atTop.mp Filter.tendsto_id).eventually
    (Filter.eventually_ge_atTop 4)).mono fun _ hR => fits_of_le hω hr hφ hR

theorem integral_weight {R : Scale} {φ : 𝓢(Space, ℂ)} (hR : Fits R φ) :
    R.val ^ 3 * (∫ t in cell, ‖dilate R φ t‖ ^ 2) = mass φ := by
  have hp : R.val ^ 3 ≠ 0 := pow_ne_zero 3 R.property.ne'
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have h := Measure.integral_comp_smul_of_nonneg volume
      (fun t : Momentum => ‖φ (WithLp.toLp 2 t)‖ ^ 2) R.val (hR := R.property.le)
    rw [integral_toLp (fun p => ‖φ p‖ ^ 2), Module.finrank_fin_fun, smul_eq_mul] at h
    unfold dilate mass
    rw [h, mul_inv_cancel_left₀ hp]
  · intro t ht
    rw [hR t, norm_zero, zero_pow two_ne_zero]
    simp only [cell, Set.mem_Icc, Pi.le_def, not_and_or, not_forall, not_le] at ht
    rcases ht with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, le_abs.mpr (.inr (by linarith))⟩
    · exact ⟨i, le_abs.mpr (.inl hi.le)⟩

theorem integrableOn_weighted {F : Momentum → ℂ} (h : IntegrableOn F zone) :
    IntegrableOn (fun k => momentumSq k * F k) zone := by
  have hc : Continuous fun k : Momentum => (momentumSq k : ℂ) := by
    unfold momentumSq
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := zone) hc.continuousOn
  refine Integrable.bdd_mul (c := C) h hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with k hk
  exact hC k hk

theorem norm_average_sub_le {G : Momentum → ℂ} (hG : IntegrableOn G zone) {R : Scale}
    {φ : 𝓢(Space, ℂ)} (hR : Fits R φ) {c : ℂ} {ε : ℝ}
    (h : ∀ t ∈ cell, dilate R φ t ≠ 0 → ‖G ((2 * Real.pi) • t) - c‖ ≤ ε) :
    ‖average R φ G - c * mass φ‖ ≤ ε * mass φ := by
  let W (t : Momentum) : ℝ := ‖dilate R φ t‖ ^ 2
  have hW : Continuous W := (continuous_dilate R φ).norm.pow 2
  have hi : IntegrableOn W cell := hW.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := cell) hW.continuousOn
  have hg : IntegrableOn (fun t => (W t : ℂ) * G ((2 * Real.pi) • t)) cell := by
    refine (integrableOn_scaled hG).bdd_mul (c := C)
      (Complex.continuous_ofReal.comp hW).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_cell] with t ht
    exact (Complex.norm_real _).trans_le (hC t ht)
  have hR0 : 0 ≤ R.val ^ 3 := pow_nonneg R.property.le 3
  rw [← integral_weight hR, average]
  have he : ((R.val ^ 3 : ℝ) : ℂ) * (∫ t in cell, (W t : ℂ) * G ((2 * Real.pi) • t)) -
      c * ((R.val ^ 3 * ∫ t in cell, W t : ℝ) : ℂ) =
      (R.val ^ 3 : ℝ) * ∫ t in cell, (W t : ℂ) * (G ((2 * Real.pi) • t) - c) := by
    simp only [mul_sub]
    have hc : IntegrableOn (fun t => (W t : ℂ)) cell := hi.ofReal
    have hs : (∫ t in cell, ((W t : ℂ) * G ((2 * Real.pi) • t) - (W t : ℂ) * c)) = _ :=
      integral_sub hg (hc.mul_const c)
    have hr : (∫ t in cell, (W t : ℂ)) = ((∫ t in cell, W t : ℝ) : ℂ) := integral_complex_ofReal
    rw [hs, integral_mul_const, hr]
    push_cast
    ring
  change ‖_ - c * ((R.val ^ 3 * ∫ t in cell, W t : ℝ) : ℂ)‖ ≤ _
  refine (congrArg norm he).trans_le ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0, mul_left_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ hR0
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul ε) ?_
  filter_upwards [ae_restrict_mem measurableSet_cell] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  by_cases hz : dilate R φ t = 0
  · simp [W, hz]
  · exact mul_le_mul_of_nonneg_right (h t ht hz) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
