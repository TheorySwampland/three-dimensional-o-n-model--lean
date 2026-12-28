module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cylinder

/-! Finite cylinder probabilities converge to the full
probability of any open observed event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open CenterPlane (observed)
open scoped ENNReal

theorem exhaust {s : Set Angle} (hs : IsOpen s) (hm : MeasurableSet[observed 2 (plane 0)] s) :
    (⋃ n, cylinder s n) = s := by
  refine Set.Subset.antisymm (Set.iUnion_subset (cylinder_subset s)) ?_
  intro σ hσ
  by_contra hh
  have hv (n : ℕ) : ∃ τ : Angle, (∀ i ∈ window n, σ i = τ i) ∧ τ ∉ s := by
    by_contra! h
    exact hh (Set.mem_iUnion.mpr ⟨n,h⟩)
  choose τ hτ hn using hv
  let v n := keep (plane 0) σ (τ n)
  have ht : Tendsto v atTop (𝓝 σ) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_subset_box {x}] with n hx
    by_cases hm' : x ∈ plane 0
    · exact (hτ n x ⟨hm',hx (Finset.mem_singleton_self x)⟩).trans
        (keep_mem σ (τ n) hm').symm
    simp [v,keep,hm']
  obtain ⟨n,hv'⟩ := (ht.eventually (hs.eventually_mem hσ)).exists
  exact hn n ((hm.2 (v n) (τ n) fun _ hx => keep_mem σ (τ n) hx).mp hv')

theorem cylinder_limit {s : Set Angle} (hs : IsOpen s)
    (hm : MeasurableSet[observed 2 (plane 0)] s) :
    Tendsto (fun n => vacuum.real (cylinder s n)) atTop (𝓝 (vacuum.real s)) := by
  have ht := tendsto_measure_iUnion_atTop (μ := vacuum) (cylinder_mono s)
  rw [exhaust hs hm] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
