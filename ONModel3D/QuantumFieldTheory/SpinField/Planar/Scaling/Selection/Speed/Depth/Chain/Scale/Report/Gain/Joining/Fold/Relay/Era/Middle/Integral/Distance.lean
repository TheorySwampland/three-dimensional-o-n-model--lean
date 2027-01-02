module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Room
import Mathlib.Tactic.Linarith

/-! Pay for a smaller lattice exclusion with the actual measured unit. The logarithmic fee is independent of the enlarged observation depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Filter Reference Real
open QFTInfra.Foundation (Point)
open Lag.Puncture
open Survey (Index)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {m g j : ℕ}
    {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Contact.Words t}
    {K : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) A}
    {P : List Signal.Mark} {ε L W δ : ℝ} {d : ℕ} {o : ℤ} {x : Point 2} {c : Site}
local notation "a₀" => Subtype.val (Signal.step F j)

def exclusion (F : Flow.Frame κ) (L : ℝ) := L+log F.period

theorem exclusion_pos (F : Flow.Frame κ) (hL : 0 ≤ L) :
    0 < exclusion F L := add_pos_of_nonneg_of_pos hL (log_pos F.period_gt)

theorem scaled_distance (hW : 1 ≤ W) (hd : (d:ℝ) ≤ F.period*F.period^j)
    (hc : exp (-L*W) ≤ a₀*‖c‖) :
    d*exp (-exclusion F L * W) ≤ ‖c‖ := by
  have hp := F.period_pos
  have he : F.period * exp (-exclusion F L * W) ≤ exp (-L*W) := by
    conv_lhs => lhs; rw [← Real.exp_log hp]
    rw [← Real.exp_add,Real.exp_le_exp,exclusion]
    linarith only [le_mul_of_one_le_right (Real.log_nonneg F.period_gt.le) hW]
  change exp (-L*W) ≤ (F.period^j)⁻¹ * ‖c‖ at hc
  rw [le_inv_mul_iff₀ (pow_pos hp _)] at hc
  refine (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans ?_
  rw [mul_comm F.period,mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (pow_pos hp _).le).trans hc

theorem physical_distance (hF : F.period = (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ))
    (h : Expense.Record K g j P) (hW : 1 ≤ W) (i : Index P)
    (hc : exp (-L*W) ≤ a₀*‖c‖) :
    (P.get i).2.1 * exp (-exclusion F L * W) ≤ ‖c‖ := by
  refine scaled_distance hW ?_ hc
  rw [hF]
  exact_mod_cast h.upper i

theorem small_radius (F : Flow.Frame κ) (o : ℤ) :
    4*(F.period^o/F.ratio.val) < 4*F.period^o := by
  have hB : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  exact mul_lt_mul_of_pos_left (div_lt_self (zpow_pos F.period_pos _) hB) (by norm_num)

theorem magnitude (F : Flow.Frame κ) (j : ℕ) {A : ℝ}
    (hc : (Signal.step F j).val * ‖c‖ ≤ A) :
    ‖c‖ ≤ F.period^j*A :=
  (inv_mul_le_iff₀ (pow_pos F.period_pos j)).mp hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
