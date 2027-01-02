module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template
import Mathlib.Tactic.Ring

/-! Match the two signed gauge times to the exact integer reference lengths, including the floor after the change of units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Network
open Network.Flow (Frame Sphere Tuning)
open Network.Flow.Mark (Book Space Leg token)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest nearest_add)
open Density.Graph
open WordJet (Direction)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {t : F.Tone}
    {d r : Spacing} {z : Site} {x : Point 2} {j : ℕ}

def phase (F : Frame κ) (n : ℤ) := n - F.octave F.ends.unit.val

theorem scale (h : ∃ v : ℤ, F.ends.unit.val = F.period^v) (n : ℤ) :
    F.period^(phase F n) * F.ends.unit.val = F.period^n := by
  obtain ⟨v,hv⟩ := h
  have ht := Flow.Slot.tuned_of_power F hv
  rw [phase,sub_eq_add_neg,zpow_add₀ F.period_pos.ne',zpow_neg,ht,
    mul_assoc,inv_mul_cancel₀ F.ends.unit.property.ne',mul_one]

theorem size (h : ∃ v : ℤ, F.ends.unit.val = F.period^v) (j m : ℕ) (n : ℤ) :
    ⌊(F.tone n * F.finer m).val/(Signal.step F j).val⌋₊ =
      Ratio.distance F j (phase F n) m := by
  change ⌊(F.period^n * (F.finer m).val)/(F.period^j)⁻¹⌋₊ = _
  rw [Ratio.distance,zpow_add₀ F.period_pos.ne',zpow_natCast,div_inv_eq_mul]
  refine congrArg Nat.floor ?_
  rw [← scale h n]
  ring

theorem original_size (h : ∃ v : ℤ, F.ends.unit.val = F.period^v) (j : ℕ) (n : ℤ) :
    ⌊(F.tone n).val/(Signal.step F j).val⌋₊ = Ratio.distance F j (phase F n) 0 := by
  rw [← size h]
  change _ = ⌊((F.tone n).val * (F.period^0)⁻¹)/(Signal.step F j).val⌋₊
  rw [pow_zero,inv_one,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
