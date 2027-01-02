module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Distance
import Mathlib.Tactic.Positivity

/-! Control the translated sampling center by the same box that contains the marked word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Reference Real
open Survey (Index extentBox)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical

variable {A κ : Type} [Fintype A] {m g j : ℕ} {F : Flow.Frame κ}
    {K : Channel (width m) A} {P : List Signal.Mark} {L W : ℝ} {c : Site}

def offsetPrice (F : Flow.Frame κ) (L : ℝ) := L + (1+11*F.period)

theorem lift_address (hW : 1 ≤ W)
    (hc : (Signal.step F j).val * ‖c‖ ≤ exp (L*W)) :
    ‖c‖ ≤ F.period^j * exp (offsetPrice F L * W) := by
  refine (magnitude F j hc).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hW))) (pow_pos F.period_pos j).le)
  unfold offsetPrice
  exact le_add_of_nonneg_right (by have := F.period_pos; positivity)

theorem axial_shift (hF : F.period = (width m:ℝ)) (h : Expense.Record K g j P)
    (hL : 0 ≤ L) (hW : 1 ≤ W) (i : Index P)
    (hc : (Signal.step F j).val * ‖c‖ ≤ exp (L*W)) :
    ‖(P.get i).1+c‖ ≤ F.period^j*exp (offsetPrice F L * W) := by
  have hz : ‖(P.get i).1‖ ≤ (extentBox m j:ℝ) :=
    mem_box_norm.mp (h.parcel.inside (Survey.included K _ P i (by simp [Survey.support])))
  rw [extentBox,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,← hF,mul_comm] at hz
  let R := 1+11*F.period
  have hR : 0 ≤ R := by unfold R; have := F.period_pos; positivity
  have h₁ := one_le_exp_iff.mpr (mul_nonneg hL (zero_le_one.trans hW))
  have h₂ : R+1 ≤ exp (R*W) :=
    (add_le_add (le_mul_of_one_le_right hR hW) le_rfl).trans (add_one_le_exp _)
  refine (norm_add_le ..).trans ((add_le_add hz (magnitude F j hc)).trans ?_)
  rw [← mul_add,offsetPrice,add_mul,exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos F.period_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)
  rw [mul_add,mul_one]
  exact add_le_add (le_mul_of_one_le_left hR h₁) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
