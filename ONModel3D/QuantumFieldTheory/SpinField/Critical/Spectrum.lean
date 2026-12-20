module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.LowFrequency

/-! Parseval for finite spin sums. The spectral density is understood
with respect to product Lebesgue measure, extended by zero outside a
period cell. The factor (2π)⁻³ is included in the density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {w : Point 2 → ℝ}

structure SpinSpectrum (ν : ProbabilityMeasure (SpinConfiguration N)) (w : Point 2 → ℝ) : Prop where
  integrable : Integrable w
  nonneg : 0 ≤ᵐ[volume] w
  coefficient : ∀ z, spinTwoPoint ν z =
    ∫ p, w p * (planeWave p (latticePoint 1 z)).re

theorem planeWave_sub (p : Point 2) (x y : Site) :
    starRingEnd ℂ (planeWave p (latticePoint 1 x)) * planeWave p (latticePoint 1 y) =
      planeWave p (latticePoint 1 (y-x)) := by
  simp only [planeWave,latticePoint,one_mul,Pi.sub_apply,Int.cast_sub,mul_sub,
    Finset.sum_sub_distrib,Complex.ofReal_sub,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  congr 1
  ring

theorem norm_frequencyPolynomial_sq (S : Finset Site) (c : Site → ℝ) (p : Point 2) :
    ‖frequencyPolynomial S c p‖^2 =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * (planeWave p (latticePoint 1 (y-x))).re := by
  have he (x y : Site) :
      starRingEnd ℂ (planeWave p (latticePoint 1 x) * (c x : ℂ)) *
        (planeWave p (latticePoint 1 y) * (c y : ℂ)) =
      (↑(c x*c y) : ℂ) * planeWave p (latticePoint 1 (y-x)) := by
    rw [← planeWave_sub,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  have hz (u : ℂ) : ‖u‖^2 = (starRingEnd ℂ u * u).re := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [hz,frequencyPolynomial,map_sum,Finset.sum_mul_sum]
  simp only [Complex.re_sum,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

namespace SpinSpectrum

private theorem integrable_term (h : SpinSpectrum ν w) (x y : Site) (c : Site → ℝ) :
    Integrable (fun p => c x * c y * (w p * (planeWave p (latticePoint 1 (y-x))).re)) := by
  refine Integrable.const_mul ?_ _
  apply h.integrable.mono'
  · exact h.integrable.aestronglyMeasurable.mul
      (Complex.continuous_re.comp (continuous_planeWave_left _)).aestronglyMeasurable
  filter_upwards [h.nonneg] with p hp
  rw [norm_mul,Real.norm_of_nonneg hp,Real.norm_eq_abs]
  exact mul_le_of_le_one_right hp ((Complex.abs_re_le_norm _).trans_eq (norm_planeWave _ _))

private theorem weighted_eq (S : Finset Site) (c : Site → ℝ) (p : Point 2) :
    w p * ‖frequencyPolynomial S c p‖^2 =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * (w p * (planeWave p (latticePoint 1 (y-x))).re) := by
  simp only [norm_frequencyPolynomial_sq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem integrable_polynomial (h : SpinSpectrum ν w) (S : Finset Site) (c : Site → ℝ) :
    Integrable (fun p => w p * ‖frequencyPolynomial S c p‖^2) := by
  simp only [weighted_eq]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    h.integrable_term _ _ _

theorem parseval (h : SpinSpectrum ν w) (S : Finset Site) (c : Site → ℝ) :
    spinForm ν S c = ∫ p, w p * ‖frequencyPolynomial S c p‖^2 := by
  simp only [weighted_eq,spinForm]
  rw [integral_finsetSum _ (fun x _ =>
    integrable_finsetSum _ (fun y _ => h.integrable_term x y c))]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => h.integrable_term x y c)]
  simp only [integral_const_mul,h.coefficient]

/-- Integrating the local pointwise lower estimate only on the ball
avoids imposing a lower bound at large momentum. -/
theorem lowFrequency (h : SpinSpectrum ν w) {C δ : ℝ} (hC : 0 ≤ C)
    (hl : ∀ n : ℕ, 0 < n → ∀ᵐ p ∂(volume : Measure (Point 2)), ‖p‖ ≤ δ →
      susceptibility ν n ≤ C * (1 + ((n : ℝ)*‖p‖)^2) * w p) :
    LowFrequencyBound ν C δ := by
  intro n hn S c r _ hr
  let B := Metric.closedBall (0 : Point 2) r
  let P := frequencyPolynomial S c
  let K := C * (1 + ((n : ℝ)*r)^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hP : IntegrableOn (fun p => ‖P p‖^2) B :=
    ((continuous_frequencyPolynomial S c).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hi : Integrable (fun p => K * (w p * ‖P p‖^2)) :=
    (h.integrable_polynomial S c).const_mul K
  have hh : 0 ≤ᵐ[volume] fun p => K * (w p * ‖P p‖^2) :=
    h.nonneg.mono fun _ hp => mul_nonneg hK (mul_nonneg hp (sq_nonneg _))
  rw [windowMass,h.parseval,← integral_const_mul,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := B) hi hh)
  apply integral_mono_ae (hP.const_mul _) hi.integrableOn
  filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet),
    ae_restrict_of_ae h.nonneg,ae_restrict_of_ae (hl n hn)] with p hp hw hbound
  have hpr : ‖p‖ ≤ r := by simpa [B,Metric.mem_closedBall] using hp
  have hk : C * (1 + ((n : ℝ)*‖p‖)^2) ≤ K :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hpr (by positivity)) 2)) hC
  exact (mul_le_mul_of_nonneg_right
    ((hbound (hpr.trans hr)).trans (mul_le_mul_of_nonneg_right hk hw))
      (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

end SpinSpectrum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
