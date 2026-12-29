module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Update

/-! # Finite reductions as integrals of conditional square roots -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Bits

variable {W : Config → ℝ}

theorem on_cell (ν : ProbabilityMeasure Config) (W : Config → ℝ) (x : Row s) (z : Row t) :
    ∃ c : ℝ, ∀ σ ∈ hit x ∩ hit z, ν.toMeasure[W | table (s ∪ t)] σ = c := by
  by_cases h : (hit x ∩ hit z).Nonempty
  · obtain ⟨τ,hτ⟩ := h
    exact ⟨ν.toMeasure[W | table (s ∪ t)] τ,fun σ hσ =>
      determined stronglyMeasurable_condExp.measurable x z σ τ hσ hτ⟩
  exact ⟨0,fun _ hσ => False.elim (h ⟨_,hσ⟩)⟩

theorem identity (x : Row s) (z : Row t) (hi : Integrable W ν.toMeasure) :
    (∫ σ in hit x ∩ hit z, root ν W (s ∪ t) σ ∂ν.toMeasure) =
      Real.sqrt (ν.toMeasure.real (hit x ∩ hit z)) *
        Real.sqrt (∫ σ in hit x ∩ hit z, W σ ∂ν.toMeasure) := by
  obtain ⟨c,hc⟩ := on_cell ν W x z
  have he := (measurable_hit x).inter (measurable_hit z)
  have h₁ : Set.EqOn (ν.toMeasure[W | table (s ∪ t)]) (fun _ => c) (hit x ∩ hit z) :=
    fun σ hσ => hc σ hσ
  have h₂ : Set.EqOn (root ν W (s ∪ t)) (fun _ => Real.sqrt c) (hit x ∩ hit z) :=
    fun σ hσ => congrArg Real.sqrt (hc σ hσ)
  rw [← setIntegral_condExp (table_le _) hi (combined x z),
    setIntegral_congr_fun he h₁,setIntegral_congr_fun he h₂,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    Real.sqrt_mul measureReal_nonneg,← mul_assoc,Real.mul_self_sqrt measureReal_nonneg]

theorem reduction_eq {F : Config → ℝ} {x y : Row s} (hf : Continuous F) (hw : Ratio x y F)
    (h : LayerBridge.Surface.Updates betaChi (area s) ν) (ht : Disjoint s t) :
    reduction (data ν) s t x y =
      ∫ σ in hit x, root ν (pair F) (s ∪ t) σ ∂ν.toMeasure := by
  rw [reduction_apply,decompose x t (integrable_root (continuous_pair hf) _ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [entry,entry,hw h ht z]
  exact (identity x z ((continuous_pair hf).integrable_of_hasCompactSupport
    (.of_compactSpace _))).symm

end Bits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
