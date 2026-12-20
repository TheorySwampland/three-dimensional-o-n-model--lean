module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OffAxis

/-! Select the continuous representative off the coordinate planes as
in the sharpness extension. The infimum of the multiplicative upper
bounds implements the Lipschitz extension in the original variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter Set
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

structure RegularSpectrum (ρ : ProbabilityMeasure FrequencyTorus)
    (F : FrequencyTorus → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ F p
  density : F =ᵐ[frequencyHaar] torusDensity ρ
  compare : ∀ {p q}, p ∈ offAxes → q ∈ offAxes → F p ≤ F q * frequencyRatio p q

variable {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ}

theorem RegularSpectrum.antitone (h : RegularSpectrum ρ F) {p q : FrequencyTorus}
    (hp : p ∈ offAxes) (hq : q ∈ offAxes) (hle : ∀ i, angleNorm (q i) ≤ angleNorm (p i)) :
    F p ≤ F q := by
  simpa only [frequencyRatio_one hle,mul_one] using h.compare hp hq

theorem RegularSpectrum.continuousAt (h : RegularSpectrum ρ F) {p : FrequencyTorus}
    (hp : p ∈ offAxes) : ContinuousAt F p := by
  have hl : ContinuousAt (fun q => F p / frequencyRatio p q) p :=
    continuousAt_const.div (continuousAt_frequencyRatio continuousAt_const continuousAt_id hp)
      (frequencyRatio_pos p p).ne'
  have hu : ContinuousAt (fun q => F p * frequencyRatio q p) p :=
    continuousAt_const.mul (continuousAt_frequencyRatio continuousAt_id continuousAt_const hp)
  have he : ∀ᶠ q in 𝓝 p, q ∈ offAxes := isOpen_offAxes.mem_nhds hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
    (he.mono fun q hq => (div_le_iff₀ (frequencyRatio_pos p q)).mpr (h.compare hp hq))
    (he.mono fun q hq => h.compare hq hp)
  · simpa only [frequencyRatio_self,div_one] using hl.tendsto
  · simpa only [frequencyRatio_self,mul_one] using hu.tendsto

theorem RegularSpectrum.unique (h : RegularSpectrum ρ F) {G : FrequencyTorus → ℝ}
    (h' : RegularSpectrum ρ G) : EqOn F G offAxes := by
  intro p hp
  have he := h.density.trans h'.density.symm
  apply le_antisymm
  · exact le_of_ae_at (h.continuousAt hp) (h'.continuousAt hp) (Eventually.of_forall fun _ => trivial)
      (he.mono fun _ e _ => e.le)
  · exact le_of_ae_at (h'.continuousAt hp) (h.continuousAt hp) (Eventually.of_forall fun _ => trivial)
      (he.mono fun _ e _ => e.ge)

private theorem exists_comparison_set (f : FrequencyTorus → ℝ)
    (he : ∀ᵐ z ∂frequencyHaar.prod frequencyHaar, f z.1 ≤ f z.2 * frequencyRatio z.1 z.2) :
    ∃ U : Set FrequencyTorus, (∀ᵐ p ∂frequencyHaar, p ∈ U) ∧
      ∀ p ∈ U, ∀ q ∈ U, f p ≤ f q * frequencyRatio p q := by
  let U := {p | p ∈ offAxes ∧
    (∀ᵐ z ∂frequencyHaar, f p ≤ f z * frequencyRatio p z) ∧
    (∀ᵐ z ∂frequencyHaar, f z ≤ f p * frequencyRatio z p)}
  have hs := (Measure.measurePreserving_swap (μ := frequencyHaar)
    (ν := frequencyHaar)).quasiMeasurePreserving.tendsto_ae.eventually he
  refine ⟨U,ae_offAxes.and ((Measure.ae_ae_of_ae_prod he).and (Measure.ae_ae_of_ae_prod hs)),?_⟩
  intro p hp q hq
  have hc : ContinuousAt (fun z => f q * frequencyRatio z q * frequencyRatio p z) q :=
    (continuousAt_const.mul (continuousAt_frequencyRatio continuousAt_id continuousAt_const
      hq.1)).mul (continuousAt_frequencyRatio continuousAt_const continuousAt_id hp.1)
  have hi : f p ≤ f q * frequencyRatio q q * frequencyRatio p q := by
    refine le_of_ae_at (μ := frequencyHaar) (f := fun _ => f p) continuousAt_const hc
      (Eventually.of_forall fun _ => trivial) ?_
    filter_upwards [hp.2.1,hq.2.2] with z h1 h2 _
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (frequencyRatio_nonneg _ _))
  simpa only [frequencyRatio_self,mul_one] using hi

theorem RepresentsSpinCorrelation.regularSpectrum {N : ℕ+}
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) :
    ∃ F, RegularSpectrum ρ F := by
  obtain ⟨U,hU,hcomp⟩ := exists_comparison_set (torusDensity ρ) (hρ.compare_ae hr hs)
  let s (p : FrequencyTorus) := (fun q => torusDensity ρ q * frequencyRatio p q) '' U
  have hne (p) : (s p).Nonempty := Set.Nonempty.image _ hU.exists
  have hl (p) : 0 ∈ lowerBounds (s p) := by
    rintro _ ⟨q,_,rfl⟩
    exact mul_nonneg ENNReal.toReal_nonneg (frequencyRatio_nonneg p q)
  have hu (p q) (hq : q ∈ U) : sInf (s p) ≤ torusDensity ρ q * frequencyRatio p q :=
    csInf_le ⟨0,hl p⟩ (mem_image_of_mem _ hq)
  refine ⟨fun p => sInf (s p),fun p => le_csInf (hne p) (hl p),?_,?_⟩
  · filter_upwards [hU] with p hp
    apply le_antisymm
    · simpa only [frequencyRatio_self,mul_one] using hu p p hp
    · refine le_csInf (hne p) ?_
      rintro _ ⟨q,hq,rfl⟩
      exact hcomp p hp q hq
  intro p r _ hr'
  refine (div_le_iff₀ (frequencyRatio_pos p r)).mp (le_csInf (hne r) ?_)
  rintro _ ⟨q,hq,rfl⟩
  rw [div_le_iff₀ (frequencyRatio_pos p r),mul_assoc,mul_comm (frequencyRatio r q)]
  exact (hu p q hq).trans (mul_le_mul_of_nonneg_left (frequencyRatio_triangle p r q hr')
    ENNReal.toReal_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
