module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Neighbor

/-!
# The two cuts on a single arm

The arm starts strictly above the first cut at height w. The second
cut separates the input at 2w from the output at 4w.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)

variable {u w a b d e s : ℕ} {x y : Site} {i j : Arm}

/-- The free portion of one arm beyond its first transverse cut. -/
def branch (u w : ℕ) := slab u (w + 1) (8 * w)
def root (u w : ℕ) := slab u (w + 1) (w + 1)
def input (u w : ℕ) := slab u (2 * w) (2 * w)
def output (u w : ℕ) := slab u (4 * w) (4 * w)
def beyond (u w : ℕ) := slab u (2 * w + 1) (8 * w)

def piece (u w : ℕ) (i : Arm) (b : Bool) : Finset Site :=
  if b then slab u (3 * w + 1) (8 * w) i else slab u (w + 1) (3 * w) i

def seam (u w : ℕ) (i : Arm) (b : Bool) : Finset Site :=
  if b then slab u (3 * w + 1) (3 * w + 1) i else slab u (3 * w) (3 * w) i

theorem branch_family (hw : 2 ≤ w) (u : ℕ) (i : Arm) :
    Family (branch u w i) (piece u w i)
      (fun b => cond b (output u w i) (input u w i)) (seam u w i) := by
  unfold branch piece output input seam
  constructor
  · rintro (_ | _) <;> exact slab_mono (by omega) (by omega)
  · rintro (_ | _) (_ | _) h <;> try exact (h rfl).elim
    · exact slab_separated (by omega)
    · exact (slab_separated (by omega)).symm
  · rintro (_ | _) <;> exact slab_mono (by omega) (by omega)
  · rintro (_ | _) <;> exact slab_mono (by omega) (by omega)
  · rintro (_ | _)
    · exact slab_separated (by omega)
    · exact (slab_separated (by omega)).symm
  · rintro (_ | _)
    · exact after_peel_high (by omega)
    · exact trim_volume (by omega) le_rfl (by omega)

theorem open_passage (hw : 1 ≤ w) (u : ℕ) :
    Joint.Passage (volume u w) (branch u w) (output u w) (input u w) (beyond u w) := by
  unfold branch output input beyond
  exact ⟨fun _ => slab_mono (by omega) (by omega), fun _ => slab_mono (by omega) le_rfl,
    fun _ => (slab_separated (by omega)).symm, fun _ => before_section (by omega)⟩

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
