module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube

/-!
# Cutting out the marked box and the six outer arms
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

theorem box_volume (h : a ≤ u) : box a ⊆ volume u w :=
  (Cut.box_subset h).trans Finset.subset_union_left

theorem marked_family (hw : 2 ≤ w) (hs : 1 ≤ s) (hu : 4 * s ≤ u) :
    Family (volume u w) (Joint.extend (box (4 * s)) (branch u w))
      (Joint.extend (box s) (input u w)) (Joint.extend (cubeWall (4 * s)) (root u w)) := by
  unfold Joint.extend branch input root
  constructor
  · rintro (_ | k)
    · exact box_volume hu
    · exact slab_volume (by omega) le_rfl
  · rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact ((slab_outside (by omega)).mono_right (Cut.box_subset hu)).symm
    · exact (slab_outside (by omega)).mono_right (Cut.box_subset hu)
    · exact arms_disjoint (by omega) (fun he => h (congrArg some he))
  · rintro (_ | k)
    · exact Cut.box_subset (by omega)
    · exact slab_mono (by omega) (by omega)
  · rintro (_ | k)
    · exact Finset.sdiff_subset
    · exact slab_mono le_rfl (by omega)
  · rintro (_ | k)
    · exact cube_disjoint hs
    · exact (slab_separated (by omega)).symm
  · rintro (_ | k)
    · exact Finset.inter_subset_left.trans (cube_inside (by omega))
    · exact after_peel_low (by omega)

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
