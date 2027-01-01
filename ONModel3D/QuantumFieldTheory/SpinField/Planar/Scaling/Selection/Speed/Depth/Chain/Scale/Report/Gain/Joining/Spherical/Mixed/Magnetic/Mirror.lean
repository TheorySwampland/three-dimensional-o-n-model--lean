module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Parity

/-! Reflect both the native pole and the Euclidean centre. No item
indices, colours, marks or scales are changed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

namespace Graph

def mirrorItem : Item → Item
  | .inl t => .inl (Atlas.reflect t.1,t.2)
  | .inr t => .inr (Atlas.reflect t.1,t.2)

def mirror (g : Graph) : Graph where
  word := ⟨g.word.1,mirrorItem ∘ g.word.2⟩
  pole i := Atlas.flip (g.pole i)
  unit i := (Atlas.flip_norm _).trans (g.unit i)

theorem mirror_center (x : Item) : (mirrorItem x).center = Atlas.reflect x.center := by
  cases x <;> rfl

theorem mirror_marks (x : Item) : (mirrorItem x).marks = x.marks := by
  cases x <;> rfl

theorem mirror_first (x : Item) : (mirrorItem x).first = x.first := by
  cases x <;> rfl

theorem mirror_last (B : ℝ) (x : Item) : (mirrorItem x).last B = x.last B := by
  cases x <;> rfl

theorem mirror_twice (x : Item) : mirrorItem (mirrorItem x) = x := by
  have h (p : Point 2) : Atlas.reflect (Atlas.reflect p) = p := by
    funext i
    unfold Atlas.reflect
    split <;> simp
  cases x <;> simp [mirrorItem,h]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
