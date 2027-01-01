module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strengthening protection for the two readings leaves the point
transition inside the same half-radius cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Registration
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Space)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "σ" => (1/(n:ℝ))

theorem guard_ratio {A : ℝ} (hf : Fit {F with protect := A}) (hl : 12 ≤ F.long)
    (he : M.guard = 16*(A*F.period)) : 64*M.guard ≤ B := by
  have ht : 1024*(A*F.period) ≤ B := room hf hl
  rw [he]
  linarith only [ht]

theorem last_cut (hg : 64*M.guard ≤ B) :
    8*M.guard*(pitch h m).val ≤ M.radius*(σ/2) := by
  apply le_of_mul_le_mul_right _ (show 0 < B from F.ratio.property)
  rw [mul_assoc,← old,total,h.size]
  have hs : 0 ≤ M.radius*σ := mul_nonneg M.radius_pos.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hg hs]

theorem Remote.exterior (hO : Remote M n v g) (hg : 64*M.guard ≤ B) :
    Outside h v g :=
  ⟨hO.packed,fun i => lt_of_le_of_lt
    (add_le_add (last_cut h hg) le_rfl) (hO.far i)⟩

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
