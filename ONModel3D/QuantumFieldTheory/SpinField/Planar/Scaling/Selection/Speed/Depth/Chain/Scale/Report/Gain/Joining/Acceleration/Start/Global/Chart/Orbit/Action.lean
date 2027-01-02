module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Localized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Symmetry.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reversal

/-! Internal parity and reflection act on unlabelled charts. Reflection is measurable, preserves all support conditions and every physical price. -/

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

theorem mirror_all (n : ℕ) : mirror (univ : Finset (Cell n)) = univ := by
  ext i
  exact iff_of_true (mem_image.mpr ⟨i.mirror,mem_univ _,Cell.mirror_mirror _⟩) (mem_univ _)

def reverse (x : V) : V := ⟨x.val.mirror,by
  have h : M.Valid Cell.center D (mirror univ) x.val.mirror := Reflected.cells x.property
  rwa [mirror_all] at h⟩

theorem reversed (x : V) : reverse (reverse x) = x :=
  Subtype.ext (Graph.mirror_mirror _)

theorem reverse_measurable (M : Model F) (n : ℕ) :
    Measurable (reverse (M := M) (n := n)) :=
  (Graph.measurable_mirror.comp measurable_subtypeVal).subtype_mk

theorem reverse_size (x : V) : Surface.size F D (reverse x).val = Surface.size F D x.val := by
  change Surface.size F D x.val.mirror = _
  simp only [Surface.size,Model.extent,Reflected.marks,Reflected.gap]
  rfl

theorem reverse_price (a : Wide) (x : V) :
    Surface.price M D a (reverse x).val = Surface.price M D a x.val := by
  change Surface.price M D a x.val.mirror = _
  simp only [Surface.price,Surface.size,Model.extent,Reflected.marks,Reflected.gap]
  rfl

theorem reverse_relax (a θ : Wide) (x : V) :
    Surface.relax a θ (plain,reverse x) = Surface.relax a θ (plain,x) := by
  simp only [Surface.relax,reverse_size]

def parity (x : V) := polarity negative x.val.word

theorem parity_measurable (M : Model F) (n : ℕ) :
    Measurable (parity (M := M) (n := n)) :=
  (Mark.Orbit.measurable_polarity negative).comp
    (Graph.measurable_word.comp measurable_subtypeVal)

theorem parity_reverse (x : V) : parity (reverse x) = parity x :=
  Reflected.sign _

theorem parity_norm (x : V) : ‖parity x‖ = 1 := by
  rw [Real.norm_eq_abs,parity,Mark.Orbit.abs_polarity]

theorem parity_bound (x : V) : |parity x| ≤ 1 :=
  (Mark.Orbit.abs_polarity negative x.val.word).le

variable (M n)

def spin : N V →L[ℝ] N V :=
  N.push id parity measurable_id (parity_measurable M n)
    zero_le_one parity_bound

def turn : N V →L[ℝ] N V :=
  N.reindex reverse (reverse_measurable M n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit
end
