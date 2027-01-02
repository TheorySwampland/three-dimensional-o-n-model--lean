module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Native
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Native prices multiply over a separated collection without a factor for the empty product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model vacuum pool_count pool_length pool_gap)
open Spherical.Projection.Registration.Patch (pair union)
open Real (exp)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {ζ s : ℝ}

theorem lengths (g h : Graph) : (union g h).word.1 = h.word.1 + g.word.1 := by
  rw [union,pool_length,Fintype.sum_bool]
  rfl

theorem counts (g h : Graph) : Network.Flow.count (union g h).word.2 =
    Network.Flow.count h.word.2 + Network.Flow.count g.word.2 := by
  rw [union,pool_count,Fintype.sum_bool]
  rfl

theorem native_union (M : Model F) (s : ℝ) (g h : Graph) :
    native M s (union g h) ≤ native M s g * native M s h := by
  have he : (union g h).gap s ≤ h.gap s + g.gap s := by
    have hx := pool_gap (Spherical.Projection.Registration.Patch.pair g h) s
    rw [Fintype.sum_bool] at hx
    exact hx
  have hs : size F s (union g h) ≤ size F s g + size F s h := by
    unfold size
    rw [counts,lengths,Nat.cast_add,Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_left he (gapRate_pos F.ratio.val).le]
  have hcost := M.cost_pos
  have hmark := M.mark_pos
  unfold native
  rw [counts,lengths,pow_add,pow_add]
  refine (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs M.loss_pos.le))
    (by positivity)).trans_eq ?_
  rw [mul_add,Real.exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
