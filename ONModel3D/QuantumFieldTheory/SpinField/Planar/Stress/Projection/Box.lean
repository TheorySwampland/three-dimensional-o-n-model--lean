module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh

/-!
# Separated products on a vanishing mesh

All centers share the same physical comparison radius. One may choose
all bounded local observations after selecting the mesh index.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

theorem boxComparison {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν) (ha : Vanishing a) :
    BoxComparison ν a := by
  intro n x y hy hx
  obtain ⟨ρ, hρ, hsep⟩ := eventually_apart hy hx
  obtain ⟨C, hC, hbound⟩ := hw n
  obtain ⟨hu, ht⟩ := floor_radius ha hρ
  refine ⟨ρ, hρ, fun k => ⌊ρ * (a k).val⁻¹⌋₊, C, hC, ht, ?_⟩
  filter_upwards [hsep, hu.eventually hbound, hu.eventually (eventually_gt_atTop 0)]
    with k hk hb hr X hX hs
  exact (hb (x k) hk).estimate hν hr hk hX hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
