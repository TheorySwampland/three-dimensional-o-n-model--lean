module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Truncation

/-!
# Local square integrability and internal symmetry under an orbit cutoff
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


variable {X : Observable} {r : ℕ}

theorem inBox_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) : InBox ν r X := by
  obtain ⟨hm, C, hc⟩ := hX
  exact ⟨hm, MemLp.of_bound hm.aestronglyMeasurable C (.of_forall fun σ => by
    simpa only [Real.norm_eq_abs] using hc σ), hs⟩

theorem Invariant.orbitCut (h : Invariant X) (j : ℕ) :
    Invariant (Construction.orbitCut X j) := by
  intro O σ τ hσ
  have he : τ ∈ orbitSet X j ↔ σ ∈ orbitSet X j := by
    unfold orbitSet
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun π => forall_congr' fun u => ?_
    let f := QFTInfra.Lattice.MaximalCorrelation.signedPermutation π (direction ∘ u)
    rw [h O (σ ∘ f) (τ ∘ f) (fun x => hσ (f x))]
  unfold Construction.orbitCut
  by_cases h0 : σ ∈ orbitSet X j
  · rw [Set.indicator_of_mem (he.mpr h0), Set.indicator_of_mem h0, h O σ τ hσ]
  · rw [Set.indicator_of_notMem (mt he.mp h0), Set.indicator_of_notMem h0]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
