module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut.Factor

/-! A pointwise upper bound for a true marginal after one lattice cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

/-- A cut between annuli costs a single constant, for all pre-existing
subgraphs and all assignments of the observed angles. -/
theorem upper (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℕ, 8 ≤ r → ∀ (Ω : Finset Site) (o : ↥Ω)
      (D : Finset LatticeBond), D ⊆ internalBonds Ω → ∀ S : Finset Site,
      (∀ x ∈ S, 2 * ‖x‖ ≤ r ∨ 2 * (r : ℝ) ≤ ‖x‖) → ∀ a,
        marginal (region Ω S) (Tube.weight betaChi o D) a ≤
          C * marginal (region Ω S) (Tube.weight betaChi o (edges D r)) a := by
  obtain ⟨C,h⟩ := response ht
  refine ⟨Real.exp (2 * C ^ 2), Real.one_le_exp (by positivity), ?_⟩
  intro r hr Ω o D hd S hs a
  exact Tube.marginal_upper_lattice o (edges_subset D r) hd (ends (by omega))
    (boundary_disjoint hr hs) (h r hr Ω S hs) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Cut
end
