module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Tip
import Mathlib.Tactic.Linarith

/-! # Conditioning on successive sections of a wing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open scoped Topology

def drop (S : Finset Sweep.Site → ℝ) (r v w d : ℝ) :=
  charge S (last r v d) (D r ∪ right r v d) (front r w)

def band (r v d e : ℝ) := right r v e \ right r v d

theorem window_band (r v d e : ℝ) : Sweep.Window (band r v d e) :=
  (window_right ..).sdiff (window_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
