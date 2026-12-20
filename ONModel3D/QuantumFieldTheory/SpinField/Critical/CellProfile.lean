module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TorusProfile
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.FejerBound

/-! Transport the same density and its axial profile to the period cube.
Off the cube we use the zero extension. The low-frequency comparison
is entirely inside the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter Set Real QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ} {A : ℝ → ℝ}

theorem RegularSpectrum.cell_ae (h : RegularSpectrum ρ F) :
    ∀ᵐ p ∂(volume : Measure (Point 2)), p ∈ frequencyCell →
      toFrequency p ∈ offAxes ∧ cellDensity ρ p = ((2*π)^3)⁻¹ * F (toFrequency p) := by
  have hm : QuasiMeasurePreserving toFrequency (volume.restrict frequencyCell)
      frequencyHaar :=
    ⟨continuous_toFrequency.aemeasurable,by rw [toFrequency_map]; exact Measure.smul_absolutelyContinuous⟩
  apply (ae_restrict_iff' frequencyCell_compact.measurableSet).mp
  filter_upwards [ae_restrict_mem frequencyCell_compact.measurableSet,
    hm.tendsto_ae.eventually ae_offAxes,hm.tendsto_ae.eventually h.density] with p hp h1 h2
  exact ⟨h1,by rw [cellDensity,indicator_of_mem hp,h2]⟩

theorem angleNorm_toFrequency {p : Point 2} (hp : p ∈ frequencyCell) (i : Fin 3) :
    angleNorm (toFrequency p i) = ‖p i‖ := by
  rw [Real.norm_eq_abs]
  exact angleNorm_toPhase (abs_le.mpr (hp i (mem_univ i)))

theorem TorusProfile.axialProfile (ha : TorusProfile F A) (h : RegularSpectrum ρ F) :
    AxialProfile (cellDensity ρ) (fun t => ((2*π)^3)⁻¹ * A t) := by
  have hc : 0 ≤ ((2*π)^3)⁻¹ := by positivity
  refine ⟨fun t ht => mul_nonneg hc (ha.nonneg t ht),
    fun _ hr _ ht hrt => mul_le_mul_of_nonneg_left (ha.decreasing hr ht hrt) hc,?_,?_,?_⟩
  · intro r hr t ht hrt
    simpa only [mul_left_comm ((2*π)^3)⁻¹] using
      mul_le_mul_of_nonneg_left (ha.weighted hr ht hrt) hc
  · filter_upwards [h.cell_ae] with p hp hpos
    have ht : min 1 ‖p‖ ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one hpos,min_le_left _ _⟩
    by_cases hcell : p ∈ frequencyCell
    · obtain ⟨ho,he⟩ := hp hcell
      rw [he]
      apply mul_le_mul_of_nonneg_left (ha.upper _ ho _ ht ?_) hc
      obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => ‖p j‖) Finset.univ_nonempty
      refine ⟨i,?_⟩
      rw [angleNorm_toFrequency hcell]
      exact (min_le_right _ _).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        fun j => hi j (Finset.mem_univ j))
    · rw [cellDensity_support ρ p hcell]
      exact mul_nonneg hc (ha.nonneg _ ht)
  · filter_upwards [h.cell_ae] with p hp hpos hle
    have ht : 3 * ‖p‖ ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
    have hcell : p ∈ frequencyCell := by
      intro i _
      apply abs_le.mp
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm p i).trans (by linarith [two_le_pi])
    obtain ⟨ho,he⟩ := hp hcell
    rw [he,mul_left_comm (4:ℝ)]
    refine mul_le_mul_of_nonneg_left (ha.lower _ ho _ ht ?_) hc
    intro i
    rw [angleNorm_toFrequency hcell]
    linarith [norm_le_pi_norm p i]

theorem RepresentsSpinCorrelation.axialProfile (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) :
    ∃ A, AxialProfile (cellDensity ρ) A := by
  obtain ⟨F,hF⟩ := hρ.regularSpectrum hr hs
  exact ⟨_,(hF.torusProfile hρ hr hs).axialProfile hF⟩

theorem lowFrequency_of_reflection (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x) :
    LowFrequencyBound ν (fejerConstant*36) (1/3) := by
  obtain ⟨ρ,hρ,_⟩ := exists_unique_spin_spectral_measure (ν := ν) hr.stationary
  obtain ⟨A,ha⟩ := hρ.axialProfile hr hs
  exact ha.lowFrequency (hρ.spinSpectrum hr hs) (Eventually.of_forall (cellDensity_support ρ)) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
