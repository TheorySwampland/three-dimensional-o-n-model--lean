module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Control every normalized Taylor term at a cost independent of the domain size per order. The finite volume contributes only a prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N W) (t : ℝ)

variable {T : Reading W} (sites : W → Finset Site)

variable {C : ℝ}
open Real (exp)
open Acceleration.Start (count_bound)

def unitCost (C : ℝ) := exp (4*D.reverseCost) * C^2 * (2*D.reverseCost)

theorem unitCost_one (hC : 1 ≤ C) : 1 ≤ D.unitCost C := by
  have hc := D.reverseCost_one
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by linarith)) (one_le_pow₀ hC))
    (by linarith)

theorem exit_bound (n k : ℕ) (μ : N W) : ‖D.exit n k μ‖ ≤ ‖μ‖ := by
  have h : ‖D.lower (show η.val ≤ (D.level n k).val from width_lower ..)‖ ≤ 1 :=
    N.norm_push_le _ _ _ _ _ _
  exact ((ContinuousLinearMap.le_opNorm _ μ).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h)))

theorem one_bound (hC : 1 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C^(X.card+i))
    (hl : l ≤ n) (hk : k ≤ n-l) :
    ‖sign k • D.exit n k (D.history x n l k (n-l-k))‖ ≤ D.unitCost C^(max n X.card) := by
  let p := max n X.card
  have hd := D.reverseCost_one
  have hd' : 0 < D.reverseCost := one_pos.trans_le hd
  have hc : 0 < C := one_pos.trans_le hC
  have he : (4*D.reverseCost*p)^k / k.factorial ≤ exp (4*D.reverseCost)^p := by
    rw [← Real.exp_mul_natCast]
    exact Real.pow_div_factorial_le_exp (x := 4*D.reverseCost*p) (by positivity) k
  have ha : ‖x l‖ ≤ (C^2)^p := by
    rw [← pow_mul]
    exact (hx l).trans (pow_le_pow_right₀ hC (by unfold p; omega))
  have hb : (2*D.reverseCost)^(n-l-k) ≤ (2*D.reverseCost)^p :=
    pow_le_pow_right₀ (by linarith only [hd]) (by unfold p; omega)
  rw [norm_smul,sign,Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_nonneg (Nat.cast_nonneg _),one_div,unitCost,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left
    ((D.exit_bound _ _ _).trans (D.history_bound x (by omega) l)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul he ha (norm_nonneg _) (by positivity))
    hb (by positivity) (by positivity))
  unfold p
  exact le_of_eq (by ring)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
