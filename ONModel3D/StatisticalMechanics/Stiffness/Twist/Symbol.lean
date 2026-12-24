module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Regular
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! Fourier inversion for the limiting transform with a displacement. It is
the regular symbol of the kernel in the sense of the stiffness interfaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open Filter MeasureTheory
open scoped Topology ComplexConjugate

variable {K : Site → ℝ} {B C : ℝ} {k l d : Momentum}

private theorem integral_exp (n : ℤ) :
    (∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (t * (n:ℝ) : ℝ))) =
      if n = 0 then 2 * (Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst n
    simp
    ring
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr h)
    have he (t : ℝ) : Complex.I * (t * (n:ℝ) : ℝ) = Complex.I * (n : ℂ) * t := by
      push_cast
      ring
    simp only [he]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff, sub_eq_zero]
    left
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨n, ?_⟩
    push_cast
    ring

/-- Orthogonality of the plane waves on the zone. -/
theorem integral_wave (x : Site) :
    (∫ k in zone, wave k x) = if x = 0 then (2 * (Real.pi : ℂ))^3 else 0 := by
  have he (k : Momentum) : wave k x =
      ∏ i, Complex.exp (Complex.I * (k i * (((-x) i : ℤ) : ℝ) : ℝ)) := by
    rw [wave_eq, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
    congr 3
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp
  simp only [he]
  rw [zone, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i t =>
      Complex.exp (Complex.I * (t * (((-x) i : ℤ) : ℝ) : ℝ)))]
  simp only [integral_exp]
  split_ifs with h
  · subst x
    simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun h0 => hi (by simpa using h0))

theorem transform_fejer (n : ℕ) (k : Momentum) :
    transform K (fejer n) k = ∑ x ∈ cube (n+1), ((fejer n x * K x : ℝ) : ℂ) * wave k x :=
  tsum_eq_sum fun x hx => by
    rw [mem_cube, not_le] at hx
    push_cast at hx
    rw [fejer_eq_zero hx.le, zero_mul, Complex.ofReal_zero, zero_mul]

theorem continuous_transform_fejer (K : Site → ℝ) (n : ℕ) : Continuous (transform K (fejer n)) := by
  simp only [funext (transform_fejer (K := K) n)]
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_wave x)

theorem isCompact_zone : IsCompact zone := isCompact_Icc

theorem integral_transform_fejer (n : ℕ) (x : Site) :
    (∫ k in zone, conj (wave k x) * transform K (fejer n) k) =
      (2 * (Real.pi : ℂ))^3 * ((fejer n x * K x : ℝ) : ℂ) := by
  have hi (y : Site) : IntegrableOn (fun k => ((fejer n y * K y : ℝ) : ℂ) * wave k (y - x)) zone :=
    (continuous_const.mul (continuous_wave _)).continuousOn.integrableOn_compact isCompact_zone
  have he (k : Momentum) : conj (wave k x) * transform K (fejer n) k =
      ∑ y ∈ cube (n+1), ((fejer n y * K y : ℝ) : ℂ) * wave k (y - x) := by
    rw [transform_fejer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg, wave_add, wave_neg]
    ring
  simp only [he]
  rw [integral_finsetSum _ fun y _ => hi y]
  simp only [integral_const_mul, integral_wave, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · ring
  · rw [mem_cube, not_le] at h
    push_cast at h
    rw [fejer_eq_zero h.le, zero_mul, Complex.ofReal_zero, mul_zero]

/-- The phase of a displacement. -/
def phase (d k : Momentum) : ℂ := Complex.exp (Complex.I * ((-∑ i, k i * d i : ℝ) : ℂ))

@[simp] theorem norm_phase (d k : Momentum) : ‖phase d k‖ = 1 := by
  rw [phase, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem continuous_phase (d : Momentum) : Continuous (phase d) := by
  unfold phase
  fun_prop

/-- The regular symbol of a kernel whose entries sit at `x + d`. -/
def symbol (K : Site → ℝ) (d k : Momentum) : ℂ := phase d k * limit K k

theorem ae_zone : ∀ᵐ k ∂(volume.restrict zone : Measure Momentum), k ∈ zone ∧ k ≠ 0 := by
  have h1 : ∀ᵐ k ∂(volume.restrict zone : Measure Momentum), k ∈ zone :=
    ae_restrict_mem isCompact_zone.measurableSet
  have h2 : ∀ᵐ k ∂(volume.restrict zone : Measure Momentum), k ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  exact h1.and h2

theorem hasSymbol (h : IsTame K C) (hB : ∀ n k, ‖transform K (fejer n) k‖ ≤ B) (d : Momentum) :
    HasSymbol K d (symbol K d) := by
  have hl : ∀ᵐ k ∂(volume.restrict zone : Measure Momentum),
      Tendsto (fun n => transform K (fejer n) k) atTop (𝓝 (limit K k)) := by
    filter_upwards [ae_zone] with k hk using tendsto_fejer_transform h hk.1 hk.2
  have hm : AEStronglyMeasurable (limit K) (volume.restrict zone) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (continuous_transform_fejer K n).aestronglyMeasurable) hl
  have hf : IsFiniteMeasure (volume.restrict zone : Measure Momentum) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_zone.measure_lt_top⟩
  refine ⟨?_, ?_, fun x => ?_⟩
  · refine Integrable.of_bound ((continuous_phase d).aestronglyMeasurable.mul hm) B ?_
    filter_upwards [ae_zone] with k hk
    rw [symbol, norm_mul, norm_phase, one_mul]
    exact norm_limit_le h hB hk.1 hk.2
  · exact ((continuous_phase d).continuousOn.mul (continuousOn_limit h)).mono fun k hk =>
      ⟨interior_subset hk.1, hk.2⟩
  · have hp : (2 * (Real.pi : ℂ)) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have he (k : Momentum) : Complex.exp (Complex.I * (∑ i, k i * ((x i : ℝ) + d i) : ℝ)) *
        symbol K d k = conj (wave k x) * limit K k := by
      rw [symbol, ← mul_assoc, phase, ← Complex.exp_add, ← wave_neg, wave_eq]
      congr 3
      rw [← mul_add, ← Complex.ofReal_add]
      congr 2
      simp only [mul_add, Finset.sum_add_distrib, Pi.neg_apply, Int.cast_neg, mul_neg,
        Finset.sum_neg_distrib, neg_neg, add_neg_cancel_right]
    simp only [he]
    have h1 : Tendsto (fun n => ∫ k in zone, conj (wave k x) * transform K (fejer n) k) atTop
        (𝓝 (∫ k in zone, conj (wave k x) * limit K k)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n =>
        ((Complex.continuous_conj.comp (continuous_wave x)).mul
          (continuous_transform_fejer K n)).aestronglyMeasurable) (integrable_const B)
          (fun n => .of_forall fun k => ?_) ?_
      · rw [norm_mul, RCLike.norm_conj, norm_wave, one_mul]
        exact hB n k
      · filter_upwards [hl] with k hk using hk.const_mul _
    have h2 : Tendsto (fun n => (2 * (Real.pi : ℂ))^3 * ((fejer n x * K x : ℝ) : ℂ)) atTop
        (𝓝 ((2 * (Real.pi : ℂ))^3 * ((1 * K x : ℝ) : ℂ))) :=
      ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_fejer x).mul_const _)).const_mul _
    simp only [integral_transform_fejer] at h1
    rw [tendsto_nhds_unique h1 h2, one_mul, mul_div_cancel_left₀ _ hp]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
