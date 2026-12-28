module

public import ONModel3D.Definition

/-! Index the two observed sets of a cut by a Boolean. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density

def swap (V W : Finset Site) : Bool → Finset Site
  | false => V
  | true => W

theorem swap_subset (V W : Finset Site) (k : Bool) : swap V W k ⊆ V ∪ W := by
  cases k
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density
