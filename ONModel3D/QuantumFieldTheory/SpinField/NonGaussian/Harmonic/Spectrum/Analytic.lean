module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Measure
public import NonzeroQFT.RegularityPropagation

/-! An exponential majorant on the coordinate cone permits holomorphic integration against the undelayed measure. -/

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

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (differentiableOn_integral_of_bounded_holomorphic)

theorem Law.analytic (h : Law G σ) {F : ℂ → EnergyPoint → ℂ} {z : ℂ}
    (hc : ∀ w, Continuous (F w)) (hd : ∀ q, Differentiable ℂ (fun w => F w q))
    (ht : 0 < t) (hb : ∀ᶠ w in 𝓝 z, ∀ q ∈ coordinateSpectralCone,
      ‖F w q‖ ≤ Real.exp (-(t*q.1))) :
    AnalyticAt ℂ (fun w => ∫ q, F w q ∂σ) z := by
  obtain ⟨U,hU,ho,hz⟩ := eventually_nhds_iff.mp hb
  let f : ℂ → EnergyPoint → ℂ := fun w => coordinateSpectralCone.indicator
    (fun q => (Real.exp (t*q.1) : ℂ) * F w q)
  have hm : IsFiniteMeasure (damp σ t) := h.finite _ ht
  have he (w : ℂ) : (∫ q, f w q ∂damp σ t) = ∫ q, F w q ∂σ := by
    rw [damp,integral_withDensity_eq_integral_toReal_smul (measurable_weight _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [h.cone] with q hq
    simp only [f,indicator_of_mem hq,weight,ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,Complex.ofReal_one,one_mul]
  simp_rw [← he]
  refine (DifferentiableOn.analyticAt ?_ (ho.mem_nhds hz))
  apply differentiableOn_integral_of_bounded_holomorphic (B := 1) ho
  · intro q
    by_cases hq : q ∈ coordinateSpectralCone
    · simp only [f,indicator_of_mem hq]
      exact ((hd q).const_mul _).differentiableOn
    simp only [f,indicator_of_notMem hq]
    exact differentiableOn_const _
  · intro w _
    exact (Continuous.aestronglyMeasurable (by fun_prop : Continuous
      (fun q : EnergyPoint => (Real.exp (t*q.1) : ℂ) * F w q))).indicator
        isClosed_coordinateSpectralCone.measurableSet
  · intro w hw q
    by_cases hq : q ∈ coordinateSpectralCone
    · rw [show f w q = _ from indicator_of_mem hq _,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (hU w hw q hq) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    simp [f,hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
