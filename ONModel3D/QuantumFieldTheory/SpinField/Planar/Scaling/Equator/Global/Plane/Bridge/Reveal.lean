module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Table

/-! # Lévy convergence for the observations of one time layer -/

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

variable {p : ℕ → Finset Bit}

theorem revealed (s : Finset Bit) (hp : Monotone p) (ht : Tendsto p atTop atTop) :
    (⨆ n : ℕ, chain s hp n) = observed 2 (level 0 0) := by
  refine le_antisymm (iSup_le fun n => table_plane _) ?_
  rw [← exact_layer]
  suffices h : Measurable[⨆ n : ℕ, chain s hp n] word from h.comap_le
  refine @Measurable.of_eval Config Bit (fun _ => Bool)
    (⨆ n : ℕ, chain s hp n) _ word fun i => ?_
  obtain ⟨n,hn⟩ := (ht.eventually_ge_atTop ({i} : Finset Bit)).exists
  have hi : i ∈ s ∪ (p n \ s) := by
    by_cases hv : i ∈ s
    · exact Finset.mem_union_left _ hv
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨hn (Finset.mem_singleton_self _),hv⟩)
  have hm : Measurable[chain s hp n] (fun σ => word σ i) := by
    intro E hE
    exact ⟨((measurable_pi_apply i).comp measurable_word) hE,fun σ τ h => by rw [mem_preimage,mem_preimage,h i hi]⟩
  exact hm.mono (le_iSup _ n) le_rfl

end Bits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
