module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the bounded geometric overhead from the window depth and the number of genuinely occupied slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}

set_option maxHeartbeats 1100000

open Fair (SlotIndex degree volume)
open Real (log)
open Acceleration.Register (width_real)

def factor (m : ℕ) (H r u B : ℝ) :=
  1 + (r * ((width m:ℝ)*(6+H)) + u) / B

theorem degree_volume (L : Finset SlotIndex) : degree L ≤ volume L :=
  sum_le_sum fun _ _ => Nat.le_add_left _ _

theorem diameter_log {B : ℝ} (hH : 0 ≤ H) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hB : 0 < B) (m n : ℕ) (W : Finset Site) (L : Finset SlotIndex) :
    log (1 + (r*diameter m H n W L + u)/B) ≤
      log (factor m H r u B) + n*log 2 + ((W.card:ℝ) + volume L) := by
  let e : ℝ := W.card + (volume L:ℝ)
  let R : ℝ := 2^n * (1+e)
  have he : 0 ≤ e := by unfold e; positivity
  have h₁ : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  have h₂ : (2:ℝ)^n ≤ R :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right he)
  have h₃ : 1+e ≤ R := le_mul_of_one_le_left (by positivity) h₁
  have h₄ : e ≤ R := (le_add_of_nonneg_left zero_le_one).trans h₃
  have hR := h₁.trans h₂
  have hd : diameter m H n W L ≤ ((width m:ℝ)*(6+H))*R := by
    rw [diameter,mul_assoc (width m:ℝ) (6+H)]
    refine mul_le_mul_of_nonneg_left ?_ (width_real m).le
    have hq : (W.card:ℝ)+degree L ≤ e := add_le_add le_rfl (Nat.cast_le.mpr (degree_volume L))
    linarith only [h₂,hR,mul_le_mul_of_nonneg_right (hq.trans h₄) hH]
  have hx : 1 + (r*diameter m H n W L + u)/B ≤ factor m H r u B * R := by
    rw [factor,add_mul,one_mul,div_mul_eq_mul_div]
    refine add_le_add hR (div_le_div_of_nonneg_right ?_ hB.le)
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hd hr) (le_mul_of_one_le_right hu hR)
  have hf : 0 < factor m H r u B := by unfold factor; positivity
  have hy : 0 < 1 + (r*diameter m H n W L + u)/B := by unfold diameter; positivity
  refine (Real.log_le_log hy hx).trans ?_
  rw [Real.log_mul hf.ne' (one_pos.trans_le hR).ne',
    show R = 2^n*(1+e) from rfl,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,← add_assoc]
  exact add_le_add le_rfl ((Real.log_le_sub_one_of_pos (show 0 < 1+e by positivity)).trans
    (by rw [add_comm,add_sub_cancel_right]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
