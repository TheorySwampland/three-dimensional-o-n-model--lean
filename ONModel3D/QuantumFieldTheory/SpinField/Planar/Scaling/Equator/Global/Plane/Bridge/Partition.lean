module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event

/-! # Partition of an observed event by the remaining digits -/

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

theorem cells (x : Row s) (t : Finset Bit) :
    hit x = ⋃ z : Row t, hit x ∩ hit z := by
  ext σ
  exact ⟨fun h => mem_iUnion.mpr ⟨readPattern t (word σ),h,rfl⟩,
    fun h => (mem_iUnion.mp h).elim fun _ h => h.1⟩

theorem decompose (x : Row s) (t : Finset Bit) {F : Config → ℝ}
    (h : Integrable F ν.toMeasure) :
    (∫ σ in hit x, F σ ∂ν.toMeasure) =
      ∑ z : Row t, ∫ σ in hit x ∩ hit z, F σ ∂ν.toMeasure := by
  conv_lhs => rw [cells x t]
  refine integral_iUnion_fintype (fun z => (measurable_hit x).inter (measurable_hit z))
    (fun z z' hne => disjoint_left.mpr fun σ hz hz' => ?_) (fun _ => h.integrableOn)
  have h₁ : readPattern t (word σ) = z := hz.2
  have h₂ : readPattern t (word σ) = z' := hz'.2
  exact hne (h₁.symm.trans h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
