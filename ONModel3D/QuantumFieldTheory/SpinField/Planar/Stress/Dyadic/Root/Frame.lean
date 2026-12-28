module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Phase

/-! The grid phase changes by the inverse matrix applied to a physical
translation. The integer carry shifts all report labels by the same
amount and all rounded centers by the physical displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Foundation

abbrev Frame := Point 2 ≃ₗ[ℝ] Point 2

namespace Frame

variable (L : Frame)

/-- The unrounded center of a report. -/
def position (ω : Point 2) (i : Site) : Point 2 :=
  L (ω + embed i)

/-- Move the origin to the lattice cell u and return to the parameter cube. -/
def move (u : Site) (ω : Point 2) : Point 2 :=
  phase (ω - L.symm (embed u))

def carry (u : Site) (ω : Point 2) : Site :=
  nearest (ω - L.symm (embed u))

def labels (u : Site) (ω : Point 2) : Site ≃ Site :=
  Equiv.addLeft (carry L u ω)

theorem preserving_move (u : Site) :
    MeasurePreserving (move L u) offsetLaw.toMeasure offsetLaw.toMeasure := by
  unfold move
  simp_rw [sub_eq_add_neg]
  exact phase_preserving _

theorem measurable_carry (u : Site) : Measurable (carry L u) :=
  measurable_nearest.comp (measurable_id.sub measurable_const)

theorem position_move (u : Site) (ω : Point 2) (i : Site) :
    position L (move L u ω) (labels L u ω i) = position L ω i - embed u := by
  change L (phase (ω - L.symm (embed u)) + embed (carry L u ω + i)) =
    L (ω + embed i) - embed u
  rw [map_add embed, phase, carry]
  rw [show ω - L.symm (embed u) - embed (nearest (ω - L.symm (embed u))) +
      (embed (nearest (ω - L.symm (embed u))) + embed i) =
        ω + embed i - L.symm (embed u) by abel, map_sub, L.apply_symm_apply]

theorem nearest_move (u : Site) (ω : Point 2) (i : Site) :
    nearest (position L (move L u ω) (labels L u ω i)) = nearest (position L ω i) - u := by
  rw [position_move,sub_eq_add_neg,← map_neg,nearest_add,sub_eq_add_neg]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
