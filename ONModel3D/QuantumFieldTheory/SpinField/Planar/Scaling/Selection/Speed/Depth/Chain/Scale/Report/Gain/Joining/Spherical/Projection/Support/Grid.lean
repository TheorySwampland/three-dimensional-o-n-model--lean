module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Spare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Grid
import Mathlib.Tactic.Positivity

/-! Exponential budget for every registration supported inside the
parent image of a connected set of child cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas Pressure.Geometry

namespace Price

variable {H A C : ℝ}

theorem grid (hh : 0 ≤ H) (ha : 0 < A) (hc : 8*(C+2) ≤ A) :
    ∃ D ≥ (0:ℝ), ∀ᶠ b : ℕ in atTop, ∀ n > 0, ∀ hb : 0 < b,
      ∀ t : Finset (Cell (n*b)), (contact (n*b) H hh).Connected t →
      ∀ y : Finset (Cell n), y ⊆ t.image (Cell.parent hb) →
        (A+2)*y.card + (C+2)*t.card ≤ A*t.card/4 + D := by
  obtain ⟨M,hm⟩ := parent_count hh
  refine ⟨(A+2)*M,by positivity,?_⟩
  filter_upwards [sufficient ha M] with b hb n hn hp t ht y hy
  exact reserve ha hc (Nat.cast_pos.mpr hp) hb
    ((Nat.cast_le.mpr (Finset.card_le_card hy)).trans (hm n hn b hp t ht))

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
