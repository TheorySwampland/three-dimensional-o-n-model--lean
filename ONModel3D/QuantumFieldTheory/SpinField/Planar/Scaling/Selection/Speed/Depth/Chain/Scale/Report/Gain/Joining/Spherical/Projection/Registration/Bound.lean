module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A growth factor per original cell and a fixed power of the ratio
suffice to pay for a change of support. No cost proportional to the
number of old chain marks is incurred. -/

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


namespace Model

variable (M : Model F)

def exponent := M.loss * gapRate F.ratio.val * rootCost M.radius

def toll (H : ℝ) := M.loss * gapRate F.ratio.val * edgeCost M.radius H

theorem reprice {Z : Reference.Gas I} {u : I → Atlas.Space} {S : Finset I}
    (hc : Z.Connected S) (hu : ∀ i, ‖u i‖ = 1)
    (hz : ∀ i j, Z.clash i j → dist (u i) (u j) ≤ H*s)
    (hh : 0 ≤ H) (hs : 0 < s) (hr : s ≤ r) (x : M.Label u s S) :
    M.price r x.val ≤ ((r/s)^M.exponent * exp (M.toll H*S.card)) * M.price s x.val := by
  have he := enlarge hc hu hz (M.location x) x.val.initial_pos M.radius_pos.le hh hs hr
  change x.val.gap r ≤ x.val.gap s +
    (rootCost M.radius * log (r/s) + S.card*edgeCost M.radius H) at he
  have h := mul_le_mul_of_nonneg_left he (mul_pos M.loss_pos (gapRate_pos F.ratio.val)).le
  rw [price,price,mul_left_comm ((r/s)^M.exponent * exp _) _ (exp _),Real.rpow_def_of_pos (div_pos (hs.trans_le hr) hs),
    ← exp_add,← exp_add]
  have ht := M.cost_pos
  have hv := M.mark_pos
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  unfold extent exponent toll
  linarith only [h]

end Model

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
