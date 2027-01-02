module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
import Mathlib.Tactic.Positivity

/-! Recover the unit-radius estimates after the observations have
been fixed. All exterior tests are still admitted. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet TreeJet Real
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {S : Finset Site}
    {k j : ℕ} {a M η : ℝ} {U : Set Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {u : I → Direction} {f : J → Direction} {X Y : (↥S → A) → Direction}

local notation "r" => Arm.test a k j

theorem restore_pair (ha : 0 < a) (h : Pair Q k r U X Y M η) :
    Pair Q k 1 U X Y (exp (a*j)*M) (exp (a*j)*η) := by
  refine ⟨⟨mul_nonneg (exp_pos _).le h.left.nonneg,h.left.region,fun y =>
    (Expense.restore ha k j _).trans (mul_le_mul_of_nonneg_left (h.left.bound y) (exp_pos _).le)⟩,
    ⟨mul_nonneg (exp_pos _).le h.right.nonneg,h.right.region,fun y =>
    (Expense.restore ha k j _).trans (mul_le_mul_of_nonneg_left (h.right.bound y) (exp_pos _).le)⟩,
    mul_nonneg (exp_pos _).le h.nonneg,?_⟩
  intro D F l hd hf
  have he : Guard k r D F l :=
    ⟨hf.nonneg,hf.region,fun y => (TreeJet.norm_scale (exp_pos _).le
      (TreeJet.test_le ha k j) k _).trans (hf.bound y)⟩
  rw [mul_assoc]
  exact (Expense.restore ha k j _).trans (mul_le_mul_of_nonneg_left (h.test hd he) (exp_pos _).le)

theorem Leg.unit (ha : 0 < a) (h : Leg Q T V U k r M η u f) :
    Leg Q T V U k 1 (exp (a*j)*M) (exp (a*j)*η) u f := by
  obtain ⟨v,hv,ht,he⟩ := h.replacement
  have hb (w : Direction) (hw : testNorm k r w ≤ M) : testNorm k 1 w ≤ exp (a*j)*M :=
    (Expense.restore ha k j _).trans (mul_le_mul_of_nonneg_left hw (exp_pos _).le)
  refine ⟨fun i => hb _ (h.price i),fun o => hb _ (h.bound o),h.zero,v,restore_pair ha hv,
    fun o => hb _ (ht o),le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)⟩
  rw [Model.fare,Model.fare,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Expense.restore ha k j _) (Q.charge_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
