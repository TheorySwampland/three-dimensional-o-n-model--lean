module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Leg
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A pointwise gap estimate for tuples of physical legs with no marked
sites. The loss enters as a single additional power of each inverse unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Real (exp log)
open Finset
open Spherical.Projection.Registration

def shift := M.loss * gapRate F.ratio.val * 8 * unitVolume

theorem shift_pos : 0 < shift M :=
  mul_pos (mul_pos (mul_pos M.loss_pos (gapRate_pos _)) (by norm_num)) unitVolume_pos

theorem gap_bound (hr : r ≤ 1) (ha : ∀ i, (a i).val ≤ r) :
    (legs c x a).gap r ≤ ∑ i, 8*unitVolume*log (r/(a i).val) := by
  have hl (i : Fin n) : (legs c x a).initialScale i ≤ r := (initial c x a i).trans_le (ha i)
  refine (radial (legs c x a).norm_point (legs c x a).initial_pos hl hr).trans_eq ?_
  exact sum_congr rfl fun i _ => by erw [initial c x a i]

private theorem exponent_bound (hu : r ≤ 1) (ha : ∀ i, (a i).val ≤ r) :
    M.loss * Model.extent F (legs c x a) r ≤
      M.loss + n*M.loss + ∑ i, log (r/(a i).val)*shift M := by
  unfold Model.extent
  rw [unmarked,Nat.cast_zero,add_zero]
  change M.loss * (1+(n:ℝ)+gapRate F.ratio.val * (legs c x a).gap r) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (gap_bound c x a hu ha) (gapRate_pos _).le))
    M.loss_pos.le) ?_
  rw [← Finset.mul_sum,← Finset.sum_mul]
  unfold shift
  exact le_of_eq (by ring)

theorem price_bound (hr : 0 < r) (hu : r ≤ 1) (ha : ∀ i, (a i).val ≤ r) :
    M.price r (legs c x a) ≤ exp M.loss * (M.cost*exp M.loss)^n *
      ∏ i, (r/(a i).val)^(shift M) := by
  unfold Model.price
  rw [unmarked,pow_zero,mul_one,show (legs c x a).word.1 = n from rfl]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent_bound M c x a hu ha))
    (pow_nonneg M.cost_pos.le _)) ?_
  rw [Real.exp_add,Real.exp_add,Real.exp_natCast_mul,Real.exp_sum,mul_pow]
  have he i : exp (log (r/(a i).val)*shift M) = (r/(a i).val)^(shift M) :=
    (Real.rpow_def_of_pos (div_pos hr (a i).property) _).symm
  simp only [he]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
