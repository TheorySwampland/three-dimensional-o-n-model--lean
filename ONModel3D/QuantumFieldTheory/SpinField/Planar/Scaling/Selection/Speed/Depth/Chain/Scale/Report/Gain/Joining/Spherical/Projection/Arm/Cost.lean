module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single chain contributes one item, its exact number of marks,
and at most a linear increase in the logarithmic expense. -/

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

variable {M : Model F}

def width (F : Frame κ) (L : ℝ) :=
  1 + gapRate F.ratio.val * rootCost L * log F.ratio.val

theorem extent (hw : Anchor w) (n : ℕ) (ha : s < hw.factor*a.val)
    (h : ∀ i, dist (g.point i) w ≤ M.radius*s) (hs : 0 < s)
    (hr : r = F.ratio.val^(n+1)*s) :
    Model.extent F (grow w hw a n g) r ≤
      Model.extent F g s + (n+1:ℝ)*width F M.radius := by
  have ht : s ≤ r := by
    rw [hr]
    exact le_mul_of_one_le_left hs.le (one_le_pow₀ F.ratio_ge)
  have he := growth hw n ha h M.radius_pos.le hs ht
  rw [hr,mul_div_cancel_right₀ _ hs.ne',Real.log_pow] at he
  have hi := mul_le_mul_of_nonneg_left he (gapRate_pos F.ratio.val).le
  have hl : ((grow w hw a n g).word.1:ℝ) ≤ g.word.1+1 := by exact_mod_cast grow_length (n := n) (a := a) (g := g) w hw
  rw [hr]
  unfold Model.extent width
  rw [grow_count]
  push_cast at hi ⊢
  linarith only [hl,hi]

theorem price (hw : Anchor w) (n : ℕ) (ha : s < hw.factor*a.val)
    (h : ∀ i, dist (g.point i) w ≤ M.radius*s) (hs : 0 < s)
    (hr : r = F.ratio.val^(n+1)*s) (hc : 1 ≤ M.cost)
    (hl : M.loss * width F M.radius ≤ 1) :
    M.price r (grow w hw a n g) ≤ M.cost*M.mark^n*exp (n+1) * M.price s g := by
  have he : M.loss * Model.extent F (grow w hw a n g) r ≤
      M.loss * Model.extent F g s + (n+1:ℝ) := by
    have hi := mul_le_mul_of_nonneg_left (extent hw n ha h hs hr) M.loss_pos.le
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ (n:ℝ)+1 by positivity)
    linarith only [hi,hh]
  have hu := pow_le_pow_right₀ hc (grow_length (n := n) (a := a) (g := g) w hw)
  have hm := M.mark_pos
  have hC := M.cost_pos
  unfold Model.price
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hu (by positivity)) (exp_le_exp.mpr he)
    (exp_pos _).le (by positivity)).trans_eq ?_
  rw [grow_count,pow_succ,pow_add,exp_add]
  ring

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
