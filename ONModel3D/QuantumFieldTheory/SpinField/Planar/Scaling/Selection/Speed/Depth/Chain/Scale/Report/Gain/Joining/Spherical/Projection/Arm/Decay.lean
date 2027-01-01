module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! After compensation the operator series of added chains has a
geometric majorant. The constants do not depend on the registration
scale, the length of the chain or the number of original labels. -/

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

variable {M : Model F} {τ : ℝ}

def budget (M : Model F) (τ : ℝ) (n : ℕ) :=
  τ * M.cost * exp 1 * exp (-3)^n

theorem budget_pos (M : Model F) (hτ : 0 < τ) (n : ℕ) : 0 < budget M τ n :=
  mul_pos (mul_pos (mul_pos hτ M.cost_pos) (exp_pos _)) (pow_pos (exp_pos _) _)

theorem series (M : Model F) (τ : ℝ) : Summable (budget M τ) :=
  (summable_geometric_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by norm_num : (-3:ℝ) < 0))).mul_left _

theorem decay (hw : Anchor w) (n : ℕ) (ha : s < hw.factor*a.val)
    (h : ∀ i, dist (g.point i) w ≤ M.radius*s) (hs : 0 < s)
    (hr : r = F.ratio.val^(n+1)*s) (hc : 1 ≤ M.cost)
    (hl : M.loss * width F M.radius ≤ 1)
    (hτ : 0 < τ) (hm : τ*M.mark ≤ exp (-4)) :
    τ^(n+1) * M.price r (grow w hw a n g) ≤ budget M τ n * M.price s g := by
  have ht := M.mark_pos
  have hi := M.cost_pos
  have hv := M.price_pos s g
  have he : τ*M.mark*exp 1 ≤ exp (-3) := by
    refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    norm_num
  refine (mul_le_mul_of_nonneg_left (price hw n ha h hs hr hc hl)
    (pow_pos hτ _).le).trans ?_
  unfold budget
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he n) (by positivity)) hv.le)
  rw [pow_succ,exp_add,show exp (n:ℝ) = exp 1^n by rw [← Real.exp_natCast_mul, mul_one],
    mul_pow,mul_pow]
  ring

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
