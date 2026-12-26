module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Multiplicity
public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Profile
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Definition
import Mathlib.Tactic

/-! The restriction to the axis stabilizer is multiplicity free.
Each oscillator multiplicity is bounded by its polarization dimension
and hence by a common occupation envelope, uniformly in the internal
type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d}

theorem envelope (hR : IsType R) (a : Occupation) :
    (multiplicity R a : ℝ) ≤ Energy.envelope N.val a := by
  have he := Nat.cast_le (α := ℝ) |>.mpr ((bound hR a).trans (dimension N a))
  simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_one, add_comm _ (1:ℝ),
    Energy.envelope] using he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
