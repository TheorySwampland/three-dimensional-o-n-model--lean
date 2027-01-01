module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Choice
import Mathlib.Tactic.NormNum

/-! The ordinary pressure model can use the protection of a larger
fitted frame. The enlargement only changes the physical guard. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Arm

open Network Network.Flow

variable {κ : Type} {F : Frame κ} {A K C η α : ℝ}
    (hf : Fit F) (hA : F.protect ≤ A) (hF : Fit {F with protect := A})
    (hk : 16 ≤ K) (hc : 1 ≤ C) (he : 0 < η) (ha : 0 < α)

def strong : Model F where
  __ := setup hf hk hc he ha
  guard := 16*(A*F.period)
  spacing := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hA F.period_pos.le) (by norm_num)
  guard_pos := (setup hF hk hc he ha).guard_pos

theorem strong_conditions (hs : η*width F (K/4) ≤ 1) :
    Conditions (strong hf hA hF hk hc he ha) (α*F.ratio.val^3) :=
  ⟨mul_pos ha (pow_pos F.ratio.property _),(reserve_exact F ha).le,hc,hs⟩

theorem strong_geometry (hl : 6 ≤ F.long) : Geometry (strong hf hA hF hk hc he ha) K := by
  have h := geometry hF hk hc he ha hl
  exact ⟨h.large,h.long,h.pos,h.surround,h.fit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Arm
end
