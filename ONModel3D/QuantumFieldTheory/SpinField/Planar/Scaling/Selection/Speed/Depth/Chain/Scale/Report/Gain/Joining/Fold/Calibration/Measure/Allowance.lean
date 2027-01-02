module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Aligned
import Mathlib.Tactic.Positivity

/-! Choose a uniform budget for the test placements, all pin values and the ordinary register. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Finset
open Packet (capacity)
open Real (exp)
open scoped Classical

variable {m N p : ℕ} {H C κ R D : ℝ} {A : Type} [Fintype A]
    {M : Finset Site}

def budget (A : Type) [Fintype A] (m : ℕ) (H C κ D R : ℝ) (p : ℕ) :=
  max 1 (max (2*capacity H*tariff m H C κ*p) (max (4*(pinCount A p*D)) R))

theorem budget_one : 1 ≤ budget A m H C κ D R p := le_max_left ..

theorem budget_rate : R ≤ budget A m H C κ D R p :=
  ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)

theorem budget_pins : 4*(pinCount A p*D) ≤ budget A m H C κ D R p :=
  ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)

theorem budget_card (hκ : 0 ≤ κ) (hp : M.card ≤ p) :
    2*capacity H*tariff m H C κ*M.card ≤ budget A m H C κ D R p := by
  have ht : 0 ≤ tariff m H C κ :=
    (mul_nonneg (Real.exp_pos _).le hκ).trans (le_max_right ..)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by positivity :
    0 ≤ 2*capacity H*tariff m H C κ)).trans ((le_max_left ..).trans (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
