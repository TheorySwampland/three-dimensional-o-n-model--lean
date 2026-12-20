module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.StencilError
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AmplitudeLower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gradient
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.GreenScale

/-! The sharp upper bound on Laplacian probes follows from the
finite-source Gaussian estimate. Its proof uses the same real scale
as the Ward lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Infrared
open Critical (RealTest)

variable {N : ℕ+} {β m α : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {e : Spin N} {μ : FieldLaw N} {R : ℕ → Scale} {v : SpinSpace N}

theorem cost_stencilSource (r : Scale) (b : SpinSpace N) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    cost (stencilSource r b f hf) = r.val⁻¹ * stiffness (compactSample r f hf) * ‖b‖^2 := by
  rw [stencilSource,cost_smul,cost_scalarSource,← Real.rpow_mul_natCast r.property.le,
    show -(1/2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,Real.rpow_neg_one,mul_assoc]

theorem laplace_upper (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hβ : 0 < β) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun j => ν.map (fluctuation v (R j))) μ)
    (b : SpinSpace N) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    β * (∫ ω, (ω (directionTest b (negativeLaplace f)))^2 ∂μ.toMeasure) ≤
      gradientEnergy f * ‖b‖^2 := by
  refine le_of_tendsto_of_tendsto ((tendsto_stencil_second hR hl b f hf).const_mul β)
    ((tendsto_stiffness hR f hf).mul_const (‖b‖^2)) (Eventually.of_forall fun j => ?_)
  have h := (le_div_iff₀ hβ).mp
    (laplace_second_moment ht hg hβ (stencilSource (R j) b f hf))
  rw [cost_stencilSource,mul_comm _ β] at h
  exact h

theorem laplace_interval (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hβ : 0 < β) (hmag : magnetization ν = m • e.val) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun j => ν.map (fluctuation (m • e.val) (R j))) μ)
    (b : SpinSpace N) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    β * (∫ ω, (ω (directionTest b (negativeLaplace f)))^2 ∂μ.toMeasure) ∈
      Set.Icc ((m * ‖transverse e b‖)^2 * gradientEnergy f) (gradientEnergy f * ‖b‖^2) :=
  ⟨ward_laplace_lower ht hg hβ.le hmag hR hl b f hf,laplace_upper ht hg hβ hR hl b f hf⟩

theorem amplitude_upper (hN : 2 ≤ N.val) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hβ : 0 < β) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation v (R n))) μ)
    (h : IsTransverseFreeField e α μ) : β * α ≤ 1 := by
  obtain ⟨b,hb,he⟩ := exists_unit_transverse hN e
  obtain ⟨f,hf,hp⟩ := exists_energy_probe
  have hx := laplace_upper ht hg hβ hR hl b f hf
  rw [h.direction_energy b f hf,he,hb,one_pow,one_mul,mul_one,← mul_assoc] at hx
  exact (mul_le_mul_iff_left₀ hp).mp (hx.trans_eq (one_mul _).symm)

theorem amplitude_interval (hN : 2 ≤ N.val) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hβ : 0 < β) (hm : 0 < m) (hmag : magnetization ν = m • e.val)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (m • e.val) (R n))) μ)
    (h : IsTransverseFreeField e α μ) : 0 < α ∧ m^2 ≤ β * α ∧ β * α ≤ 1 := by
  have hlo := amplitude_lower hN ht hg hβ.le hmag hR hl h
  exact ⟨pos_of_mul_pos_right ((sq_pos_of_pos hm).trans_le hlo) hβ.le,hlo,
    amplitude_upper hN ht hg hβ hR hl h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
