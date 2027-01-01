module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Satellite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Merge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Express every branch center in the common coordinates of the
letter cylinder. This includes the original unmarked endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical Network NonGaussian MeasureTheory Stress.Fixed Reference
open Network.Diagram (Branch Chain)
open Magnetic.Word.Geometry (scene)
open Recovery.Letter (Sensor)
open Chain.Scale.Report.Gain.Carrier (reader)
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Network.Flow.Mark (Book)
open StatisticalMechanics (shift move)
open Meet.Reading

local notation "Ω" => SpinConfiguration 2
variable {A κ : Type} [Fintype A] {L m N j B : ℕ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {t : F.Tone} {b : Book κ}
    {R ρ : Spacing} {T ε : ℝ} {ν : ProbabilityMeasure Ω}
    {i : Chain (Contact.form t)} {v : Branch (Contact.form t)}
    (h : Entry.Context K N R ρ b t j ε)
    (P : Sensor A 0 L)
    (hf : Tree.Fits R T F.protect B (scene t)) (hF : F.ratio.val = (B:ℝ))
    (he : (spacing T).val * width L = (Signal.step F j).val)
local notation "S₀" => box (Survey.extentBox m j)
local notation "e₀" => Tree.entry R T B (scene t)
local notation "r₀" => Tree.exitAt R T B (scene t)
local notation "y₀" => Tree.anchor T (scene t)
local notation "z₀" => Target.origin T B (scene t)
local notation "U₀" => Entry.terminal m N R ρ b t j

namespace Entry.Context

abbrev lastKernel (v : Branch (Contact.form t)) :
    Kernel (↥(box (Survey.extentBox m j)) → A) (Output A (U₀ v)) :=
  sample K (U₀ v) (h.last v).within

include hF he in
theorem endpoint_distance (l : Diagram.Leg (Contact.form t)) :
    dist (center 0 L (Layout.point b t j (.inl l)).1) (y₀ (.inl l) - z₀) ≤ 10 * (width L:ℝ) := by
  let a := spacing T
  let c := Signal.step F j
  let x := y₀ (.inl l)
  let y := z₀
  let u := ((scene t).1 l).1
  let w := Signal.shift B (scene t)
  have hv : a.val ≤ c.val := (le_mul_of_one_le_right a.property.le
    (Nat.one_le_cast.mpr (Block.width_pos _))).trans_eq he
  have hx : ‖Stress.position a x-u‖ ≤ c.val := by
    rw [← dist_eq_norm]
    exact (Collision.rounded_dist a u).trans hv
  have hy : ‖Stress.position a y-w‖ ≤ c.val := by
    rw [← dist_eq_norm]
    exact (Collision.rounded_dist a w).trans hv
  let p := Stress.position c (Layout.point b t j (.inl l)).1
  have hp : ‖u-w-p‖ ≤ c.val := by
    rw [norm_sub_rev,← dist_eq_norm]
    dsimp only [p,Layout.point]
    rw [Short.mark_eq _ _ _ _ (by trivial : Geometry.Allowed (.inl l : Cut.Atom (Contact.form t))),
      Signal.place,Geometry.loc,show Signal.shift F.ratio.val (scene t) = w by unfold w; rw [← hF]]
    exact Collision.rounded_dist _ _
  rw [dist_comm,dist_eq_norm]
  apply le_of_mul_le_mul_left _ a.property
  refine (Target.norm_site a _).trans ?_
  rw [Target.difference he,mul_left_comm a.val,he]
  have hu : ‖(Stress.position a x - Stress.position a y)-(u-w)‖ ≤
      ‖Stress.position a x-u‖ + ‖Stress.position a y-w‖ := by
    rw [show Stress.position a x - Stress.position a y - (u-w) =
      (Stress.position a x-u)-(Stress.position a y-w) by abel]
    exact norm_sub_le ..
  refine (norm_sub_le_norm_sub_add_norm_sub (Stress.position a x - Stress.position a y) (u-w) p).trans ?_
  linarith only [hx,hy,hp,hu,show 0 < c.val from c.property]

end Entry.Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
