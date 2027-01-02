module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! When testing a unit-radius replacement against a shorter disk, pay for restoring only the external test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {S : Finset Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) I}
    {k n : ℕ} {r δ η M H ε : ℝ} {v f : J → Direction} {X : I → Direction}

open Real (exp)
variable {U : Set Site} {F G : (↥S → A) → Direction} {j : ℕ}

local notation "ρ" => Arm.test ε k j

omit [Fintype A] in
theorem guard (hε : 0 < ε) (h : Guard k 1 U F M) :
    Guard k ρ U F M :=
  ⟨h.nonneg,h.region,fun x =>
    (norm_scale (Real.exp_pos _).le (TreeJet.test_le hε k j) k _).trans (h.bound x)⟩

theorem restore (hε : 0 < ε) (h : Pair Q k 1 U F G M η) :
    Pair Q k ρ U F G M (η*exp (ε*j)) := by
  refine ⟨guard hε h.left,guard hε h.right,mul_nonneg h.nonneg (Real.exp_pos _).le,?_⟩
  intro W X D hd hx
  have hb : Guard k 1 W X (exp (ε*j)*D) :=
    ⟨mul_nonneg (Real.exp_pos _).le hx.nonneg,hx.region,fun x =>
      (Expense.restore hε k j (X x)).trans
        (mul_le_mul_of_nonneg_left (hx.bound x) (Real.exp_pos _).le)⟩
  rw [mul_assoc]
  exact (norm_scale (Real.exp_pos _).le (TreeJet.test_le hε k j) k _).trans (h.test hd hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
