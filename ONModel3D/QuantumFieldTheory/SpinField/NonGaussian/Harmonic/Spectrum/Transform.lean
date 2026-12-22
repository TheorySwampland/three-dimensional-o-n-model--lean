module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Energy

/-! Uniqueness of the positive time transform identifies a pushforward even before its complete momentum support is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}

theorem finite_of_integrable (hi : Integrable (fun q : EnergyPoint =>
    Real.exp (-(t*q.1))) σ) : IsFiniteMeasure (damp σ t) := by
  rw [← integrable_const_iff_isFiniteMeasure one_ne_zero (β := ℝ),damp,
    integrable_withDensity_iff (measurable_weight _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [weight,ENNReal.toReal_ofReal (Real.exp_nonneg _),one_mul] using hi

theorem Law.map_eq (h : Law G σ) {B : EnergyPoint → EnergyPoint} (hm : Measurable B)
    (ha : ∀ᵐ q ∂σ, 0 ≤ (B q).1)
    (hb : Integrable (fun q => Real.exp (-(1*(B q).1))) σ)
    (he : ∀ t : ℝ, 0 < t → ∀ y : Plane,
      (∫ q, packetEnergyFourierKernel t y (B q) ∂σ) = (G (place t y) : ℂ)) :
    σ.map B = σ := by
  let ρ := σ.map B
  have hf : IsFiniteMeasure (damp ρ 1) := by
    apply finite_of_integrable
    exact (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr hb
  let μ : FiniteMeasure EnergyPoint := ⟨damp ρ 1,hf⟩
  let τ : FiniteMeasure EnergyPoint := ⟨damp σ 1,h.finite 1 one_pos⟩
  have hp : ∀ᵐ q ∂ρ, 0 ≤ q.1 :=
    (ae_map_iff hm.aemeasurable (measurableSet_le measurable_const measurable_fst)).mpr ha
  have hh : μ = τ := by
    apply ConstructiveQFT.Model.Ising3D.ScalingLimit.packetEnergyFourier_injective μ τ
      ((damp_ac ρ 1).ae_le hp) ((damp_ac σ 1).ae_le (energy h.cone))
    intro t ht y
    have hpos : 0 < t+1 := by linarith
    change (∫ q, packetEnergyFourierKernel t y q ∂damp ρ 1) =
      ∫ q, packetEnergyFourierKernel t y q ∂damp σ 1
    rw [transform_damp,transform_damp,h.represent _ hpos,← he _ hpos]
    exact integral_map hm.aemeasurable (by unfold packetEnergyFourierKernel; fun_prop)
  have hh' : damp ρ 1 = damp σ 1 := congrArg FiniteMeasure.toMeasure hh
  simpa only [damp_add,add_neg_cancel,damp_zero] using congrArg (fun m => damp m (-1)) hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
