module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A linear increase of the depth threshold pays for one full geometric charge and retains half of the original exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Weight (start)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Strict Shielded Fixed)
open Joining.Passage (Annular)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Letter.Packet.Field (Realizes)
open Carrier.Tier (Route)
open Meet.Mixing (mean)
open Real

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A]
    {m g j : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {μ : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Critical.Interaction.Kernel 2}
    {δ ε B C L c ρ d : ℝ} {F : Frame κ} {b : Book κ}
    {r : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {e D v b₀ a : ℝ} {p : Letters (A × Tag.Bits)}

theorem reserve {x : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hs : B/(c/2) ≤ C) (hj : Meet.Weight.start C x ≤ j) :
    L*exp (-c*(j:ℝ)) * exp (B*x) ≤ L*exp (-(c/2)*(j:ℝ)) := by
  have h₁ : C*(1+x) ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hj)
  have h₂ : B ≤ C*(c/2) := (div_le_iff₀ (half_pos hc)).mp hs
  have h₃ : B*x ≤ (c/2)*(j:ℝ) := by
    have h₄ : C*x ≤ (j:ℝ) := by linarith only [h₁,hC]
    rw [mul_comm (c/2)]
    exact (mul_le_mul_of_nonneg_right h₂ hx).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h₄ (half_pos hc).le)
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h₃])) hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price
end
