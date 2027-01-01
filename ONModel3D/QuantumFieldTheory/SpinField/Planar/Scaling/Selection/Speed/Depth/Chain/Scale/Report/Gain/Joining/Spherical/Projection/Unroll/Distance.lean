module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A long ratio of twelve periods leaves half of the parent radius
for all of the cut clearances. The stronger numerical choice concerns
the last cut of the measured chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

theorem room (hf : Fit F) (hl : 12 ≤ F.long) :
    1024*(F.protect*F.period) ≤ F.ratio.val := by
  have hp := hf.pos
  by_cases he : 1024*F.period ≤ F.protect
  · exact le_trans (by linarith only [mul_le_mul_of_nonneg_left he hp.le]) hf.ratio.le
  have hq : 4 ≤ F.period := by linarith only [hf.protect,he]
  have ht : 1024*F.period ≤ F.period^6 := by
    have hu : (4:ℝ)^5 ≤ F.period^5 := pow_le_pow_left₀ (by norm_num) hq _
    linarith only [mul_le_mul_of_nonneg_right hu F.period_pos.le]
  have hu : F.period^12 ≤ F.ratio.val := pow_le_pow_right₀ F.period_gt.le hl
  have hv := pow_le_pow_left₀ (mul_nonneg (by norm_num) F.period_pos.le) ht 2
  linarith only [mul_lt_mul_of_pos_right (lt_of_not_ge he) F.period_pos,hu,hv]

theorem cut_radius (hl : 12 ≤ F.long) (hg : M.guard = 16*(F.protect*F.period)) :
    8*M.guard*(pitch h m).val ≤ M.radius*(σ/2) := by
  apply le_of_mul_le_mul_right _ (show 0 < B from F.ratio.property)
  rw [mul_assoc,← old,total,hg,h.size]
  have hs : 0 ≤ M.radius*σ := mul_nonneg M.radius_pos.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (room h.ready.fit hl) hs]

theorem outside (hl : 12 ≤ F.long) (hg : M.guard = 16*(F.protect*F.period))
    (hp : Patch.Cut.Packed M g)
    (hd : ∀ i, M.radius*(σ/2) + M.guard*g.finalScale B i < dist (g.point i) v) :
    Outside h v g :=
  ⟨hp,fun i => lt_of_le_of_lt (add_le_add (cut_radius h hl hg) le_rfl) (hd i)⟩

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
