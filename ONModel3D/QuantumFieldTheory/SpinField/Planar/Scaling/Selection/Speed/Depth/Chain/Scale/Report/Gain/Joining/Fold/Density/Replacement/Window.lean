module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.LocalTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The enlarged domain and the translated insertion fit a shared sparse allowance. The clipping threshold absorbs both the word length and the uniform cost of the centered input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement

open Finset WordJet Real
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical


def budget (m C : ℕ) :=
  max (TreeJet.Layout.budget m 1) (Lag.Endcap.Domain.budget (TreeJet.Layout.budget m 1) C)

theorem domain (m C j : ℕ) :
    Relay.Layout.domain m (C*j) ⊆ box ⌈exp (budget m C * (j:ℝ))⌉₊ :=
  ((Relay.Layout.domain_bound (m := m) (N := 1) le_rfl).trans
    (Lag.Endcap.Domain.window (TreeJet.Layout.budget m 1) C j)).trans
      (Critical.Cut.box_subset (Nat.ceil_mono (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) (Nat.cast_nonneg _)))))

theorem payment {B : ℝ} (hB : 1 ≤ B) {n j : ℕ} (hj : 1 ≤ j) (hn : n ≤ j) (A σ D : ℝ) :
    2*exp (A*j)*exp (σ*j)*Still.charge B (-(D+1+A+σ+B)) j n ≤ exp (-D*j) := by
  have h₂ : (2:ℝ) ≤ exp (j:ℝ) :=
    le_trans (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hj]) (add_one_le_exp _)
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) (exp_pos _).le)
    (amplitude hB hn _) (Still.charge_nonneg hB _ _ _) (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add,← exp_add]
  congr 1
  ring

theorem join {u v w : Direction} {k j : ℕ} {D : ℝ} (hj : 1 ≤ j)
    (hu : testNorm k 1 (u-v) ≤ exp (-(D+1)*j))
    (hv : testNorm k 1 (v-w) ≤ exp (-(D+1)*j)) :
    testNorm k 1 (u-w) ≤ exp (-D*j) := by
  have h₂ : (2:ℝ) ≤ exp (j:ℝ) :=
    le_trans (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hj]) (add_one_le_exp _)
  rw [← sub_add_sub_cancel u v w]
  refine (map_add_le_add ..).trans ((add_le_add hu hv).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
