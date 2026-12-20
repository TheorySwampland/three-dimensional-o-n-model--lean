module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Subsequence
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! For the physical fluctuation, full weak convergence already implies
convergence of all mixed moments. It suffices to identify the limits of
sequences of real scales with a single transverse amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {μ : FieldLaw N}

theorem fluctuation_limit_iff_weak_of_infrared (he : InfraredControl β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) :
    HasFieldLimit atTop (fun R => ν.map (fluctuation v R)) μ ↔
      Tendsto (fun R => ν.map (fluctuation v R)) atTop (𝓝 μ) :=
  ⟨fun h => h.1,hasFieldLimit_of_weak
    (fun R _ f => integrable_fluctuation_product ν v R f)
    (fun _ hR => exists_fluctuation_limit_subseq_of_infrared he hβ hv hR)⟩

theorem fluctuation_limit_iff_unique_of_infrared (he : InfraredControl β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) :
    HasFieldLimit atTop (fun R => ν.map (fluctuation v R)) μ ↔
      ∀ R : ℕ → Scale, Tendsto R atTop atTop → ∀ ρ : FieldLaw N,
        HasFieldLimit atTop (fun j => ν.map (fluctuation v (R j))) ρ → ρ = μ :=
  hasFieldLimit_iff_unique_subseq
    (fun R _ f => integrable_fluctuation_product ν v R f)
    (fun _ hR => exists_fluctuation_limit_subseq_of_infrared he hβ hv hR)

theorem fluctuation_limit_iff_weak (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) :
    HasFieldLimit atTop (fun R => ν.map (fluctuation v R)) μ ↔
      Tendsto (fun R => ν.map (fluctuation v R)) atTop (𝓝 μ) :=
  fluctuation_limit_iff_weak_of_infrared (InfraredControl.of_ergodic he hβ) hβ hv

theorem fluctuation_limit_iff_unique (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) :
    HasFieldLimit atTop (fun R => ν.map (fluctuation v R)) μ ↔
      ∀ R : ℕ → Scale, Tendsto R atTop atTop → ∀ ρ : FieldLaw N,
        HasFieldLimit atTop (fun j => ν.map (fluctuation v (R j))) ρ → ρ = μ :=
  fluctuation_limit_iff_unique_of_infrared (InfraredControl.of_ergodic he hβ) hβ hv

theorem goldstone_limit_iff_subseq (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    {m : ℝ} {e : Spin N} (hmag : magnetization ν = m • e.val) :
    (∃ (α : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
      HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ) ↔
    ∃ α : ℝ, 0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      ∀ R : ℕ → Scale, Tendsto R atTop atTop → ∀ ρ : FieldLaw N,
        HasFieldLimit atTop (fun j => ν.map (fluctuation (m • e.val) (R j))) ρ →
          IsTransverseFreeField e α ρ := by
  constructor
  · rintro ⟨α,μ,F,hα,hl,hu,hF,hμ,hg⟩
    have hf : F = fluctuation (m • e.val) := funext fun r => fluctuation_unique (hF r)
    subst F
    refine ⟨α,hα,hl,hu,fun R hR ρ hρ => ?_⟩
    rwa [(fluctuation_limit_iff_unique he hβ hmag).mp hμ R hR ρ hρ]
  · rintro ⟨α,hα,hl,hu,hg⟩
    obtain ⟨R,hR⟩ := exists_seq_tendsto (atTop : Filter Scale)
    obtain ⟨k,μ,hk,hμ⟩ := exists_fluctuation_limit_subseq he hβ hmag hR
    have hm := hg (R ∘ k) (hR.comp hk.tendsto_atTop) μ hμ
    refine ⟨α,μ,fluctuation (m • e.val),hα,hl,hu,isFluctuation _,?_,hm⟩
    exact (fluctuation_limit_iff_unique he hβ hmag).mpr fun T hT ρ hρ =>
      (hg T hT ρ hρ).unique hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
