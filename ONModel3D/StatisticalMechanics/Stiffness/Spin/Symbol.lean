module

public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Fourier
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Modulus

/-! The extended density of a normalized scalar observable recovers its
two-point kernel by Fourier inversion, so it is a regular symbol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin

open Filter MeasureTheory Set Real UnitAddTorus
open QuantumFieldTheory.SpinField.Critical QuantumFieldTheory.SpinField.OrderedPhase.Spectral

variable {G : Site → ℝ} {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ} {B : ℝ}

/-- On the period cube the extension agrees almost everywhere with the spectral density. -/
theorem extend_ae (h : RegularSpectrum ρ F) (hp : Profile (fun a => F (toFrequency a)) B) :
    ∀ᵐ k ∂(volume.restrict zone : Measure Momentum),
      extend (fun a => F (toFrequency a)) k = torusDensity ρ (toFrequency k) := by
  rw [zone_eq]
  have hm : QuasiMeasurePreserving toFrequency (volume.restrict frequencyCell)
      frequencyHaar :=
    ⟨continuous_toFrequency.aemeasurable,by
      rw [toFrequency_map]; exact Measure.smul_absolutelyContinuous⟩
  filter_upwards [ae_restrict_mem frequencyCell_compact.measurableSet,
    hm.tendsto_ae.eventually ae_offAxes,hm.tendsto_ae.eventually h.density] with k hk h0 hd
  have hz : k ∈ zone := by rwa [zone_eq]
  have hn (i) : k i ≠ 0 := fun e => h0 i (by simp [toFrequency,toPhase,e])
  have ha : (fun i => |k i|) ∈ octant := fun i => ⟨abs_pos.mpr (hn i),abs_le_of_mem hz i⟩
  have he (i) : angleNorm (toFrequency (fun i => |k i|) i) = angleNorm (toFrequency k i) := by
    rw [angleNorm_octant ha,angleNorm_toFrequency hk,Real.norm_eq_abs]
  rw [hp.extend_eq hz hn,← hd]
  exact le_antisymm (h.antitone (offAxes_octant ha) h0 fun i => (he i).ge)
    (h.antitone h0 (offAxes_octant ha) fun i => (he i).le)

private theorem integrable_density (ha : ρ.toMeasure ≪ frequencyHaar) :
    IntegrableOn (fun k => torusDensity ρ (toFrequency k)) zone := by
  have hi : Integrable (torusDensity ρ) frequencyHaar := by
    unfold torusDensity
    simpa only [mul_one] using
      (integrable_toReal_rnDeriv_mul_iff ha).mpr (integrable_const (1:ℝ))
  have hm : Integrable (torusDensity ρ) ((volume.restrict frequencyCell).map toFrequency) := by
    rw [toFrequency_map]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  rw [zone_eq]
  exact hm.comp_measurable continuous_toFrequency.measurable

private theorem integral_density (hρ : Represents G ρ) (ha : ρ.toMeasure ≪ frequencyHaar)
    (x : Site) : (∫ k in zone, (torusDensity ρ (toFrequency k) : ℂ) * mFourier x (toFrequency k)) =
      (2 * (π : ℂ)) ^ 3 * (G x : ℂ) := by
  have hm : Measurable fun q => (torusDensity ρ q : ℂ) * mFourier x q :=
    (Complex.measurable_ofReal.comp (measurable_torusDensity ρ)).mul
      (mFourier x).continuous.measurable
  rw [zone_eq,← integral_map continuous_toFrequency.aemeasurable (f := fun q =>
    (torusDensity ρ q : ℂ) * mFourier x q) hm.aestronglyMeasurable,toFrequency_map,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),← hρ x,
    ← integral_rnDeriv_smul ha]
  simp only [torusDensity,Complex.real_smul]
  push_cast
  rfl

/-- Reflection-positive input data determine a regular symbol of the kernel. -/
theorem exists_symbol (hρ : RegularInput G ρ) :
    ∃ F : Momentum → ℂ, HasSymbol G 0 F ∧ IsScaleRegular 1 F := by
  obtain ⟨F,hF⟩ := hρ.regularSpectrum
  obtain ⟨B,hB,hp⟩ := profile_of_regular hF (hρ.diagonalOrder hF)
  have ha := hρ.absolutelyContinuous
  have he := extend_ae hF hp
  refine ⟨fun k => (extend (fun a => F (toFrequency a)) k : ℂ),⟨?_,?_,fun x => ?_⟩,
    hp.scaleRegular hB⟩
  · exact ((integrable_density ha).congr (he.mono fun _ h => h.symm)).ofReal
  · exact Complex.continuous_ofReal.comp_continuousOn
      (hp.extend_continuousOn.mono (sdiff_subset_sdiff_left interior_subset))
  · have hx : (∫ k in zone, Complex.exp (Complex.I * (∑ i, k i * ((x i : ℝ) +
        (0 : Momentum) i) : ℝ)) * (extend (fun a => F (toFrequency a)) k : ℂ)) =
          (2 * (π : ℂ)) ^ 3 * (G x : ℂ) := by
      rw [← integral_density hρ.modes ha]
      refine integral_congr_ae ?_
      filter_upwards [he] with k hk
      simp only [Pi.zero_apply,add_zero]
      rw [wave_eq,hk,mul_comm]
    rw [hx,mul_div_cancel_left₀]
    simp [pi_ne_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin
end
