module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Geometry

/-! A product of normalized deletion factors for a separated family in
the infinite-volume free state. No common containing box is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem factors_separated (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Fintype K] (r : ℝ), 0 < r →
      ∀ (D : K → Finset LatticeBond) (A : K → Finset Site) (x : K → Site),
        (∀ k, ∀ e ∈ D k, e.1 ∈ A k ∧ target e ∈ A k) →
        (∀ k, ∀ u ∈ A k, ‖u - x k‖ ≤ d * r) →
        (Pairwise fun i j => ∀ u ∈ A i, ∀ v ∈ A j, r ≤ ‖u - v‖) →
        (∫ σ, ∏ k, factor ν (D k) σ ∂ν.toMeasure) ≤ C ^ Fintype.card K := by
  obtain ⟨M, _, hM⟩ := uniform_separated ht d hd
  refine ⟨Real.exp (2 * M), Real.exp_pos _, ?_⟩
  intro K _ r hr D A x ha hx hs
  have hdis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j h
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    have hi := hs h u hu u hv
    rw [sub_self, norm_zero] at hi
    exact hr.not_ge hi
  rw [← Finset.card_univ]
  refine integral_prod_factor_le hν ha hdis ?_ _
  intro i t hi
  refine hM r hr (x i) _ _ (hx i) ?_
  intro u hu v hv
  obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hv
  exact hs (fun h : i = j => hi (h.symm ▸ hj)) _ hu _ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end
