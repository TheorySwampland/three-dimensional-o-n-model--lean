module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Definition
public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTile

/-! Cubic cells of odd lattice width, with a freely chosen origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

def width (L : ℕ) : ℕ := 2 * L + 1

def center (c : Site) (L : ℕ) (v : Site) : Site := c + width L • v

def tile (c : Site) (L : ℕ) (v : Site) : Finset Site :=
  move (center c L v) (box L)

def ball (c : Site) (L : ℕ) (v : Site) (m : ℕ) : Finset Site :=
  move (center c L v) (box (m * width L + L))

theorem width_pos (L : ℕ) : 0 < width L := Nat.succ_pos _

theorem mem_move_box (c : Site) (x : Site) (L : ℕ) :
    x ∈ move c (box L) ↔ ‖x - c‖ ≤ (L : ℝ) := by
  rw [← Critical.mem_box_norm, ← mem_move c (x - c), show c + (x - c) = x by abel]

theorem center_dist (c : Site) (L : ℕ) (i j : Site) :
    dist (center c L i) (center c L j) = (width L : ℝ) * ‖i - j‖ := by
  rw [center,center,dist_add_left]
  exact Critical.contactTile_dist (width_pos L) i j

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
