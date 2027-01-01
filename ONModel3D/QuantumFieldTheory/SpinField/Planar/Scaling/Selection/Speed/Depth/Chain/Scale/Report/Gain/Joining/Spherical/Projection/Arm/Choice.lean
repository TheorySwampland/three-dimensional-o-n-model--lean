module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose physical arm parameters after fixing the frame. A long
ratio with at least six periods has room for the stronger native
protection constant on the sphere. -/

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
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

variable {K C η α : ℝ}

theorem room (h : Fit F) (hl : 6 ≤ F.long) :
    128*(F.protect*F.period) < F.ratio.val := by
  have hp := h.pos
  by_cases he : 128*F.period ≤ F.protect
  · exact lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_left he hp.le]) h.ratio
  have hq : 32 ≤ F.period := by linarith only [h.protect,he]
  have ht : 128*F.period < F.period^3 := by
    have hu : (32:ℝ)^2 ≤ F.period^2 := pow_le_pow_left₀ (by norm_num) hq _
    linarith only [mul_le_mul_of_nonneg_right hu F.period_pos.le,F.period_pos]
  have hu : F.period^6 ≤ F.ratio.val := pow_le_pow_right₀ F.period_gt.le hl
  have hv := pow_le_pow_left₀ (mul_nonneg (by norm_num) F.period_pos.le) ht.le 2
  linarith only [mul_lt_mul_of_pos_right (lt_of_not_ge he) F.period_pos,hu,hv]

def reserve (F : Frame κ) (α : ℝ) := markPrice F.ratio.val / α * exp 1

theorem reserve_exact (F : Frame κ) (ha : 0 < α) :
    (α*F.ratio.val^3) * reserve F α = exp (-4) := by
  have hB : 0 < F.ratio.val := F.ratio.property
  rw [reserve,markPrice,inv_pow]
  calc
    _ = exp (-5)*exp 1 := by field_simp
    _ = _ := by rw [← exp_add]; norm_num

def setup (h : Fit F) (hk : 16 ≤ K) (hc : 1 ≤ C) (he : 0 < η) (ha : 0 < α) :
    Model F where
  guard := 16*(F.protect*F.period)
  radius := K/4
  cost := C
  mark := reserve F α
  loss := η
  spacing := le_rfl
  guard_pos := by linarith only [h.protect,mul_le_mul_of_nonneg_left F.period_gt.le h.pos.le]
  radius_pos := by linarith only [hk]
  cost_pos := zero_lt_one.trans_le hc
  mark_pos := mul_pos (div_pos (markPrice_pos F.ratio.property) ha) (exp_pos _)
  loss_pos := he

variable (h : Fit F) (hk : 16 ≤ K) (hc : 1 ≤ C) (he : 0 < η) (ha : 0 < α)

theorem conditions (hs : η*width F (K/4) ≤ 1) :
    Conditions (setup h hk hc he ha) (α*F.ratio.val^3) :=
  ⟨mul_pos ha (pow_pos F.ratio.property _),(reserve_exact F ha).le,hc,hs⟩

theorem geometry (hl : 6 ≤ F.long) : Geometry (setup h hk hc he ha) K := by
  have ht := room h hl
  have hp : 0 < K := by linarith only [hk]
  have hu := mul_lt_mul_of_pos_right ht hp
  have hv := mul_pos hp F.ratio.property
  constructor
  · change 4 ≤ K/4
    linarith only [hk]
  · linarith only [h.protect,h.ratio,sq_nonneg (F.protect-1)]
  · exact hp
  · change 2*(K/4)*(16*(F.protect*F.period)) < K*F.ratio.val
    linarith only [hu,hv]
  change 2*(16*(F.protect*F.period))*K ≤ K/4*F.ratio.val
  linarith only [hu]

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
