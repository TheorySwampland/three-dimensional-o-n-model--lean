module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Transport

/-! Group the pointwise conditions, with the same cost and the same measured equation for every input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

open Pressure.Convolution (inventory lift)
open Pressure.Grid.Reading (step_pos)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)
open Reflected (reflect)

open Pressure.Grid.Symmetry (polarity_eq polarity_join polarity_square)
open Pressure.Convolution (reversal reversal_project reversal_lift)
open Pressure.Grid.Orbit (mirror mirror_twice mirror_card)
variable {r A : ℝ} {hA : 0 ≤ A} {hn : 0 < n} {hθ : M.loss ≤ θ.val}
    {R S : Rows M n} {T : ℕ → Table.Map (Surface.Chart M n)}

structure Arrow (η : Wide) (B : ℝ) (hθ : M.loss ≤ θ.val) (hn : 0 < n)
    (r A : ℝ) (hA : 0 ≤ A) (T : ℕ → Table.Map (Surface.Chart M n)) (R : Rows M n) : Prop where
  tested : ∀ p i f, Measurable fun g => N.eval _ (R p i g) f
  support : Retains R
  bound : Paid η θ B R
  localize : Localized hθ hn r A hA R
  balance : Balances θ T R

def halfway (R S : Rows M n) : Rows M n := fun p i x => (2:ℝ)⁻¹ • (R p i x + S p i x)

def signed (R : Rows M n) : Rows M n := fun p i x => parity x • spin M n (R p i x)

def mirrored (R : Rows M n) : Rows M n :=
  fun p i x => turn M n (R p.mirror i (reverse x))

theorem untag_add (hθ : M.loss ≤ θ.val) (v w : N V) :
    untag hθ (v+w) = untag hθ v + untag hθ w := by
  simp only [untag,map_add]

theorem untag_smul (hθ : M.loss ≤ θ.val) (c : ℝ) (v : N V) :
    untag hθ (c • v) = c • untag hθ v := by
  simp only [untag,map_smul]

theorem output_halfway (hθ : M.loss ≤ θ.val) (R S : Rows M n) (p : Y) (i : ℕ) (x : V) :
    output hθ (halfway R S) p i x =
      (2:ℝ)⁻¹ • (output hθ R p i x + output hθ S p i x) := by
  simp only [output,halfway,untag_add,untag_smul]

theorem output_signed (hθ : M.loss ≤ θ.val) (R : Rows M n) (p : Y) (i : ℕ) (x : V) :
    output hθ (signed R) p i x = parity x • neg (output hθ R p i x) := by
  simp only [output,signed,untag_smul,untag_spin]

theorem output_mirrored (hθ : M.loss ≤ θ.val) (R : Rows M n) (p : Y) (i : ℕ) (x : V) :
    output hθ (mirrored R) p i x = reflect (output hθ R p.mirror i (reverse x)) := by
  simp only [output,mirrored,untag_turn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit
end
