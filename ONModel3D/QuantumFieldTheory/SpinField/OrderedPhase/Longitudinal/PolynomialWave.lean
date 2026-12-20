module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PolynomialDegree
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ContinuousLimit

/-! Joint long waves through degree four (longitudinal-zero/short.md, line 9).
The vector map is used on represented readings only. It identifies actual
functions on the sphere, even when their polynomial expressions differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open PolynomialField
open Critical (RealTest)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {F G : Spin N → ℝ}

theorem DegreeLE.mem_range {d : ℕ} (h : DegreeLE d F) (hd : d ≤ 4) :
    F ∈ LinearMap.range (affineReading (encode N)) := by
  obtain ⟨c,b,hb⟩ := h.represents hd
  exact ⟨(c,b),funext fun s => (hb s).symm⟩

theorem HasWave.pair (h : HasWave (encode N) ν W)
    (hF : DegreeLE 4 F) (hG : DegreeLE 4 G) (f g : RealTest) :
    Tendsto (fun r => ∫ σ, scalarSample ν F r f σ * scalarSample ν G r g σ ∂ν.toMeasure)
      atTop (𝓝 (⟪W F,W G⟫_ℝ * newtonPair f g)) :=
  h (hF.mem_range le_rfl) (hG.mem_range le_rfl) f g

theorem HasWave.energy (h : HasWave (encode N) ν W) (hF : DegreeLE 4 F)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun r => ∫ σ, (scalarSample ν F r (negativeLaplace f) σ)^2 ∂ν.toMeasure)
      atTop (𝓝 (‖W F‖^2 * gradientEnergy f)) := by
  have ht := h.pair hF hF (negativeLaplace f) (negativeLaplace f)
  rw [real_inner_self_eq_norm_sq,newtonPair,integral_negativeLaplace_newton_energy f hf] at ht
  simpa only [sq] using ht

theorem HasWave.eq_zero_iff (h : HasWave (encode N) ν W) (hF : DegreeLE 4 F)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) (hp : 0 < gradientEnergy f) :
    W F = 0 ↔ Tendsto (fun r => ∫ σ, (scalarSample ν F r (negativeLaplace f) σ)^2
      ∂ν.toMeasure) atTop (𝓝 0) := by
  have ht := h.energy hF f hf
  refine ⟨fun h₀ => by simpa [h₀] using ht,fun h₀ => ?_⟩
  have hz := (mul_eq_zero.mp (tendsto_nhds_unique ht h₀)).resolve_right hp.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem HasWave.const (h : HasWave (encode N) ν W) (c : ℝ) : W (fun _ => c) = 0 := by
  obtain ⟨f,hf,hp⟩ := exists_energy_probe
  apply (h.eq_zero_iff (DegreeLE.const c) hf hp).mpr
  simp [scalarSample]

theorem exists_polynomial_wave_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν) :
    ∃ (W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N))
      (A : LinearMap.BilinForm ℝ (SpinSpace (width N))) (μ : FieldLaw (width N)),
      HasWave (encode N) ν W ∧
      (∀ p q, ⟪W (affineReading (encode N) p), W (affineReading (encode N) q)⟫_ℝ = A p.2 q.2) ∧
      CommonAmplitude (imageLaw (encode N) ν) A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (polynomialField (encode N) ν r)) μ := by
  obtain ⟨δ,hδ,hc⟩ := exists_infraredControl_encode N hβ
  obtain ⟨A,μ,h,hμ,hl⟩ := exists_encoded_limit_of_two_le hN hβ he
  obtain ⟨W,hW,hA⟩ := exists_wave (continuous_encode N) (hc ν he) hδ h
  exact ⟨W,A,μ,hW,hA,h,hμ,hl⟩

theorem exists_polynomial_wave (hN : 4 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν) :
    ∃ (W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N))
      (A : LinearMap.BilinForm ℝ (SpinSpace (width N))) (μ : FieldLaw (width N)),
      HasWave (encode N) ν W ∧
      (∀ p q, ⟪W (affineReading (encode N) p), W (affineReading (encode N) q)⟫_ℝ = A p.2 q.2) ∧
      CommonAmplitude (imageLaw (encode N) ν) A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (polynomialField (encode N) ν r)) μ :=
  exists_polynomial_wave_of_two_le (by omega) hβ he

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
