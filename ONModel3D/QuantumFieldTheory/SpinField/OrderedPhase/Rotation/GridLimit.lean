module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.GridError
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CorrelationDecay

/-! The limit of the centered two-point functions is represented by
a locally integrable displacement kernel. Its inverse-distance bound
holds for signed correlations and precludes any diagonal term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Rotation

open Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {R : ℕ → Scale}

theorem tendsto_fluctuation_pair {v : SpinSpace N}
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation v (R n))) μ) (f g : SpinTest N) :
    Tendsto (fun n => ∫ σ, fluctuation v (R n) σ f * fluctuation v (R n) σ g ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, ω f * ω g ∂μ.toMeasure)) := by
  have h := (hl.2 2 ![f,g]).2.2
  simp only [mixedMoment_fluctuation] at h
  simpa only [mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using h

theorem exists_displacement_kernel (hr : IsReflectionPositiveState ν.toMeasure)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (b : SpinSpace N) :
    ∃ (B : ℝ) (C : Point 2 → ℝ), 0 < B ∧ LocallyIntegrable C volume ∧
      (∀ᵐ z ∂volume, ‖C z‖ ≤ B / ‖z‖) ∧ Represents μ b C := by
  let K := Spectral.corr ν (Spectral.probe ν b)
  obtain ⟨B,hB,hK⟩ := Spectral.exists_probe_decay hr b
  obtain ⟨k,C,hk,hm,hb,hw⟩ := exists_grid_limit K hK R
  refine ⟨B,C,hB,locallyIntegrable_displacement hm hb,hb,?_⟩
  intro f g hf hg
  have ht := hw _ (continuous_averaged f g hf hg) (compact_averaged f g hf hg)
  have hd := tendsto_grid_error hB.le hK (hR.comp hk.tendsto_atTop) f g hf hg
  have hs := hd.add ht
  simp only [Function.comp_apply,K,sub_add_cancel,zero_add,integral_displacement hm hb f g hf hg,
    integral_grid_pair _ _ f g hf hg] at hs
  exact tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_fluctuation_pair hl (directionTest b f) (directionTest b g)).comp hk.tendsto_atTop)
    hs (Eventually.of_forall fun j => fluctuation_pair_discrete hr.stationary b (R (k j)) f g hf hg)

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
