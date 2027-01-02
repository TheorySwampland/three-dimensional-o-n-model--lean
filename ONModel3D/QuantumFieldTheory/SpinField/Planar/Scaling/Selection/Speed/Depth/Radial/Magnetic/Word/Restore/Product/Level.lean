module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Definition

/-! The scale seen at a restarted observation is the same scale selected on the original physical chart. All coarsenings use this one origin of levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (MeshScale)
open Chain.Scale.Report.Gain.Joining.Division (center)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable [Fintype I] (c : Chart m n H t p d)

namespace Chart

def rawLevel (k i l : ℕ) := k+1+(i+l)+1

def ruler (m n k i : ℕ) : MeshScale m where
  side := scale (spacing m n (k+1+i)) m
  positive := scale_pos _ _
  step := step_size _ _

theorem at_raw_level (k i l : ℕ) : (ruler m n k i).side (rawLevel k i l) = c.a l := by
  change scale _ _ _ = _
  rw [rawLevel,node_size,← Nat.add_assoc,c.shifted]

include c in
theorem at_base (k i : ℕ) (z : Site) :
    axis ((ruler m n k i).side (rawLevel k i 0)) z =
      Chain.Scale.Report.Gain.Joining.Division.center n z := by
  rw [c.at_raw_level,c.first]
  rfl

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
