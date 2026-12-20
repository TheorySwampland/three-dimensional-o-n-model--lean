module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ZeroMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ScalarFluctuation

/-! The scalar field problem reduces exactly to decay of second moments.
Absolute summability of the connected two-point function suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 1)} {e : Spin 1}

theorem goldstone_one_iff_second (hβ : 0 < β) (hν : IsErgodicGibbsState β ν)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val) :
    (∃ (α : ℝ) (μ : FieldLaw 1) (F : Scale → SpinConfiguration 1 → Field 1),
      0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
      HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ) ↔
    ∀ f : SpinTest 1, Tendsto (fun R : Scale =>
      ∫ σ, (fluctuation (magnetization ν) R σ f)^2 ∂ν.toMeasure) atTop (𝓝 0) := by
  rw [← fluctuation_limit_zero_iff hν hβ rfl,hmag]
  constructor
  · rintro ⟨α,μ,F,_,_,_,hF,hμ,hg⟩
    have he := hg.unique (transverseFreeField_zeroLaw e α)
    have hf : F = fluctuation (m • e.val) := funext fun r => fluctuation_unique (hF r)
    rwa [hf,he] at hμ
  · exact goldstone_one_of_zero_limit β hβ ν m hm e hmag _ (isFluctuation _)

theorem scalar_limit_zero_of_summable (hβ : 0 < β) (hν : IsErgodicGibbsState β ν)
    (hs : Summable (truncated ν)) :
    HasFieldLimit atTop (fun R => ν.map (fluctuation (magnetization ν) R)) (zeroLaw 1) :=
  (fluctuation_limit_zero_iff hν hβ rfl).mpr (tendsto_scalar_second hν.2.1 hs)

theorem goldstone_one_of_summable (hβ : 0 < β) (hν : IsErgodicGibbsState β ν)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val) (hs : Summable (truncated ν)) :
    ∃ (α : ℝ) (μ : FieldLaw 1) (F : Scale → SpinConfiguration 1 → Field 1),
      0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
      HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ :=
  (goldstone_one_iff_second hβ hν hm hmag).mpr (tendsto_scalar_second hν.2.1 hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
