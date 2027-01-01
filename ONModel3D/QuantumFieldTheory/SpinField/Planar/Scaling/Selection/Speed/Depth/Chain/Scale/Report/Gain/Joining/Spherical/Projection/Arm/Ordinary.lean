module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Rod
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All intermediate measurements on one rod still use units that
are exact powers of the period. They never exceed the final unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

variable {M : Model F} {K : ℝ}

namespace Rod

variable (h : Rod M K s n) (i : Fin n)

def spacing : Spacing := ⟨K*level F s i.val,mul_pos h.place.pos (h.positive i)⟩

include h in
theorem below : level F s i.val ≤ F.ratio.val^n*s :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ F.ratio_ge i.isLt) h.pos.le

theorem unitAt (hs : K*(F.ratio.val^n*s) ≤ 1/4) :
    Patch.UnitAt F K (level F s i.val) (h.spacing i) := by
  refine ⟨h.positive i,rfl,?_,(mul_le_mul_of_nonneg_left (h.below i) h.place.pos.le).trans hs⟩
  obtain ⟨j,hj⟩ := h.lattice
  refine ⟨j+((F.long*(i.val+1):ℕ):ℤ),?_⟩
  change K*(F.ratio.val^(i.val+1)*s) = _
  rw [zpow_add₀ F.period_pos.ne',zpow_natCast,← hj,pow_mul,mul_assoc,mul_comm _ s]
  rfl

end Rod

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
