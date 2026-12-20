module

public import NonzeroQFT.SpectralTubeIntegral
public import NonzeroQFT.SpectralPacketUncompact
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniform continuity bounds away from the edge of the spectral tube.
The energy bound in NonzeroQFT.SpectralMultiplier absorbs the derivative
of the exponential without any moment assumption on the packet measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateTubeMargin packetEnergyFourier)

variable {d : ℝ}

private theorem spectral_exp_sub_le (hd : 0 < d) {z w : Fin 3 → ℂ}
    (hz : d ≤ coordinateTubeMargin 0 z) (hw : d ≤ coordinateTubeMargin 0 w)
    {u : ℝ × EuclideanSpace ℝ (Fin 2)} (hu : u ∈ coordinateSpectralCone) :
    ‖Complex.exp (spectralTubeExponent z u) - Complex.exp (spectralTubeExponent w u)‖ ≤
      3 / d * ‖z - w‖ := by
  have hE := spectralCone_energy_nonneg hu
  have hm (v : Fin 3 → ℂ) (hv : d ≤ coordinateTubeMargin 0 v) :
      (spectralTubeExponent v u).re ≤ -d * u.1 :=
    (re_spectralTubeExponent_le v hu).trans (mul_le_mul_of_nonneg_right (neg_le_neg hv) hE)
  have hdiff : spectralTubeExponent z u - spectralTubeExponent w u =
      spectralTubeExponent (z - w) u := by
    simp only [spectralTubeExponent,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have hbound : u.1 * Real.exp (-d * u.1) ≤ 1 / d := by
    simpa only [pow_one,Nat.factorial_one,Nat.cast_one] using spectral_energy_pow_exp_bound hd hE 1
  calc
    _ ≤ Real.exp (-d * u.1) * ‖spectralTubeExponent z u - spectralTubeExponent w u‖ :=
      (convex_halfSpace_re_le (-d * u.1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := Complex.exp) (fun x _ => (Complex.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x hx => (Complex.norm_exp x).le.trans (Real.exp_le_exp.mpr hx)) (hm w hw) (hm z hz)
    _ ≤ Real.exp (-d * u.1) * (3 * ‖z - w‖ * u.1) := by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left (norm_spectralTubeExponent_le _ hu) (Real.exp_nonneg _)
    _ = 3 * ‖z - w‖ * (u.1 * Real.exp (-d * u.1)) := by ring
    _ ≤ 3 * ‖z - w‖ * (1 / d) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

theorem norm_spectralTubeTransform_sub_le (hd : 0 < d)
    (σ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hσ : σ.toMeasure.support ⊆ coordinateSpectralCone)
    {z w : Fin 3 → ℂ} (hz : d ≤ coordinateTubeMargin 0 z) (hw : d ≤ coordinateTubeMargin 0 w) :
    ‖spectralTubeTransform σ.toMeasure z - spectralTubeTransform σ.toMeasure w‖ ≤
      3 / d * σ.toMeasure.real Set.univ * ‖z - w‖ := by
  have hi (v : Fin 3 → ℂ) (hv : d ≤ coordinateTubeMargin 0 v) :
      Integrable (fun u => Complex.exp (spectralTubeExponent v u)) σ.toMeasure := by
    apply Integrable.of_bound (Complex.continuous_exp.comp
      (continuous_spectralTubeExponent v)).aestronglyMeasurable 1
    filter_upwards [σ.toMeasure.support_mem_ae] with u hu
    exact spectralTubeExp_contracts (hd.le.trans hv) ⟨u,hσ hu⟩
  rw [spectralTubeTransform,spectralTubeTransform,← integral_sub (hi z hz) (hi w hw)]
  refine (norm_integral_le_of_norm_le_const (C := 3 / d * ‖z - w‖) ?_).trans_eq
    (mul_right_comm _ _ _)
  filter_upwards [σ.toMeasure.support_mem_ae] with u hu
  exact spectral_exp_sub_le hd hz hw (hσ hu)

/-- Real time and the two transverse coordinates lie in a tube of margin
at least `d` as soon as time is at least `d`. -/
theorem norm_packetEnergyFourier_sub_le (hd : 0 < d)
    (σ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hσ : σ.toMeasure.support ⊆ coordinateSpectralCone)
    {s t : ℝ} (hs : d ≤ s) (ht : d ≤ t) (y z : EuclideanSpace ℝ (Fin 2)) :
    ‖packetEnergyFourier σ s y - packetEnergyFourier σ t z‖ ≤
      3 / d * σ.toMeasure.real Set.univ * (‖s - t‖ + ‖y - z‖) := by
  let V (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℂ :=
    ![(r : ℂ),((x 0 : ℝ) : ℂ),((x 1 : ℝ) : ℂ)]
  have hm (r x) : coordinateTubeMargin 0 (V r x) = r := by
    simp [V,coordinateTubeMargin_zero]
  have he (r x) : packetEnergyFourier σ r x = spectralTubeTransform σ.toMeasure (V r x) :=
    (spectralTubeTransform_real σ.toMeasure r x).symm
  have hv : ‖V s y - V t z‖ ≤ ‖s - t‖ + ‖y - z‖ := by
    have hy (i : Fin 2) : ‖y i - z i‖ ≤ ‖s - t‖ + ‖y - z‖ :=
      (PiLp.norm_apply_le (y - z) i).trans (le_add_of_nonneg_left (norm_nonneg _))
    have ho (a b : ℝ) : ‖(a : ℂ) - (b : ℂ)‖ = ‖a - b‖ := by
      rw [← Complex.ofReal_sub,Complex.norm_real]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact (ho s t).trans_le (le_add_of_nonneg_right (norm_nonneg (y - z)))
    · exact (ho (y 0) (z 0)).trans_le (hy 0)
    · exact (ho (y 1) (z 1)).trans_le (hy 1)
  rw [he,he]
  exact (norm_spectralTubeTransform_sub_le hd σ hσ (hs.trans_eq (hm s y).symm)
    (ht.trans_eq (hm t z).symm)).trans (mul_le_mul_of_nonneg_left hv (by positivity))

theorem exists_packetEnergyFourier_bound (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ σ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)),
      σ.toMeasure.support ⊆ coordinateSpectralCone → ∀ {s t : ℝ}, d ≤ s → d ≤ t →
      ∀ y z : EuclideanSpace ℝ (Fin 2),
        ‖packetEnergyFourier σ s y - packetEnergyFourier σ t z‖ ≤
          A * σ.toMeasure.real Set.univ * (‖s - t‖ + ‖y - z‖) :=
  ⟨3 / d,by positivity,norm_packetEnergyFourier_sub_le hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
