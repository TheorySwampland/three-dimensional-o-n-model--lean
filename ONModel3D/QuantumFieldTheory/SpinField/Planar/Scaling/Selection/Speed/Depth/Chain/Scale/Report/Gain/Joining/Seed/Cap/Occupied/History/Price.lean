module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An occupied price uses the true physical powers and the union of the native graph with all its historical sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Atlas (Space area)
open Spherical.Atlas.Gap (cover total mass density)
open Spherical.Mixed (Graph)
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric
open scoped Classical

variable {s t L D d : ℝ} {z : Space}

open Spherical.Projection.Registration (Model position pool_point pool_initial pool_length pool_count)
open Spherical.Projection.Registration.Patch (pair union)
open Real (exp)
variable {κ : Type} {F : Frame κ} {M : Model F} {ζ : ℝ}

namespace Cloud

variable {a b : Cloud} {g h : Graph} {A : ℝ}

def amount (F : Frame κ) (D : ℝ) (a : Cloud) (g : Graph) :=
  1 + (g.word.1:ℝ) + Network.Flow.count g.word.2 +
    gapRate F.ratio.val * (a.add (actual g)).cost D

def price (M : Model F) (ζ D : ℝ) (a : Cloud) (g : Graph) :=
  M.cost^g.word.1 * M.mark^(Network.Flow.count g.word.2) * exp (ζ * amount F D a g)

theorem price_pos (M : Model F) (ζ D : ℝ) (a : Cloud) (g : Graph) :
    0 < price M ζ D a g :=
  mul_pos (mul_pos (pow_pos M.cost_pos _) (pow_pos M.mark_pos _)) (Real.exp_pos _)

theorem join_price (M : Model F) (hζ : 0 < ζ) (hl : ζ ≤ M.loss)
    (he : (b.add (actual (union g h))).cost D ≤
      (a.add (actual g)).cost D + h.gap s + A) :
    price M ζ D b (union g h) ≤ exp (ζ*gapRate F.ratio.val*A) *
      (price M ζ D a g * native M s h) := by
  have hd := mul_le_mul_of_nonneg_left he (gapRate_pos F.ratio.val).le
  have hi : amount F D b (union g h) ≤ amount F D a g + size F s h +
      gapRate F.ratio.val * A := by
    unfold amount size
    rw [counts,lengths,Nat.cast_add,Nat.cast_add]
    linarith only [hd]
  have ht : ζ*amount F D b (union g h) ≤ ζ*gapRate F.ratio.val*A +
      (ζ*amount F D a g + M.loss*size F s h) := by
    linarith only [mul_le_mul_of_nonneg_left hi hζ.le,
      mul_le_mul_of_nonneg_right hl (size_nonneg F s h)]
  have hcost := M.cost_pos
  have hmark := M.mark_pos
  unfold price native
  rw [counts,lengths]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by positivity)).trans_eq ?_
  rw [pow_add,pow_add,Real.exp_add,Real.exp_add]
  ring

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
