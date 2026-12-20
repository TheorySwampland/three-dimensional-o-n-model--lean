module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveGram
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CommonAmplitude

/-! The long-wave vector of a scalar single-site reading, as used in
longitudinal-zero/short.md, lines 7–11. Its inner products are the Newton
coefficients, including when the form has a nontrivial kernel. -/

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

variable {N M : ℕ+} {Q : Spin N → Spin M} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {δ : ℝ} {A : LinearMap.BilinForm ℝ (SpinSpace M)}

def HasWave (Q : Spin N → Spin M) (ν : ProbabilityMeasure (SpinConfiguration N))
    (W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace M) : Prop :=
  ∀ {F G : Spin N → ℝ}, F ∈ LinearMap.range (affineReading Q) →
    G ∈ LinearMap.range (affineReading Q) → ∀ f g : RealTest,
      Tendsto (fun r => ∫ σ, scalarSample ν F r f σ * scalarSample ν G r g σ ∂ν.toMeasure)
        atTop (𝓝 (⟪W F,W G⟫_ℝ * newtonPair f g))

theorem tendsto_affine_pair (hQ : Continuous Q) (hc : InfraredControl δ (imageLaw Q ν))
    (hδ : 0 < δ) (h : CommonAmplitude (imageLaw Q ν) A) (p q : ℝ × SpinSpace M)
    (f g : RealTest) :
    Tendsto (fun r => ∫ σ, scalarSample ν (affineReading Q p) r f σ *
      scalarSample ν (affineReading Q q) r g σ ∂ν.toMeasure)
      atTop (𝓝 (A p.2 q.2 * newtonPair f g)) := by
  have ht := tendsto_pair_of_common_of_infrared hc hδ (directionTest p.2 f)
    (directionTest q.2 g) _ fun hR hl => h.limit hR hl p.2 q.2 f g
  refine ht.congr fun r => ?_
  rw [integral_imageLaw Q ν hQ
    (F := fun σ => fluctuation (magnetization (imageLaw Q ν)) r σ (directionTest p.2 f) *
      fluctuation (magnetization (imageLaw Q ν)) r σ (directionTest q.2 g))
    ((continuous_fluctuation_eval _ _ _).mul (continuous_fluctuation_eval _ _ _))]
  simp_rw [scalarSample_affineReading hQ]

theorem nonneg_amplitude (hc : InfraredControl δ (imageLaw Q ν)) (hδ : 0 < δ)
    (h : CommonAmplitude (imageLaw Q ν) A) (b : SpinSpace M) : 0 ≤ A b b := by
  obtain ⟨R,μ,hR,hl⟩ := exists_centered_limit_of_infrared hc hδ
  obtain ⟨f,hf,hp⟩ := exists_energy_probe
  apply nonneg_of_mul_nonneg_left _ hp
  rw [← h.energy hR hl b f hf]
  exact integral_nonneg fun _ => sq_nonneg _

theorem exists_wave (hQ : Continuous Q) (hc : InfraredControl δ (imageLaw Q ν))
    (hδ : 0 < δ) (h : CommonAmplitude (imageLaw Q ν) A) :
    ∃ W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace M, HasWave Q ν W ∧
      ∀ p q, ⟪W (affineReading Q p), W (affineReading Q q)⟫_ℝ = A p.2 q.2 := by
  obtain ⟨T,hT⟩ := exists_waveRoot h.symm (nonneg_amplitude hc hδ h)
  let S := T.comp (LinearMap.snd ℝ ℝ (SpinSpace M))
  have hz (p) (hp : affineReading Q p = 0) : S p = 0 := by
    obtain ⟨f,hf,hpos⟩ := exists_energy_probe
    have ht := tendsto_affine_pair hQ hc hδ h p p (negativeLaplace f) (negativeLaplace f)
    rw [newtonPair,integral_negativeLaplace_newton_energy f hf] at ht
    simp only [hp,scalarSample_zero,zero_mul,integral_zero] at ht
    have hh := tendsto_nhds_unique ht tendsto_const_nhds
    change T p.2 = 0
    have hzero : A p.2 p.2 = 0 := (mul_eq_zero.mp hh).resolve_right hpos.ne'
    rw [← hT,real_inner_self_eq_norm_sq] at hzero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  obtain ⟨W,hW⟩ := exists_waveMap (affineReading Q) S hz
  have eqn (p q) : ⟪W (affineReading Q p),W (affineReading Q q)⟫_ℝ = A p.2 q.2 := by
    rw [hW,hW]
    exact hT p.2 q.2
  refine ⟨W,?_,eqn⟩
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ f g
  rw [eqn]
  exact tendsto_affine_pair hQ hc hδ h p q f g

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
