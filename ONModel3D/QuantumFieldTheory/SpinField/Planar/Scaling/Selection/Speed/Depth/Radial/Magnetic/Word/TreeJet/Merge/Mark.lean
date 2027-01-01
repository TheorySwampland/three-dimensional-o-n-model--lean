module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.House
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Hidden
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Advance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Turn support in the common letter chart into locality at the
physical mark for arbitrary observations, including the child product. -/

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

variable {k : ℕ}
local notation "n₀" => Cut.Lattice.wall R T B (scene t) i k
local notation "p₀" => Layout.physical T B t i

include h hf hF he in
theorem cover_housed (hk : k < (Contact.form t).2.2 i + 1)
    {I : Type} [Fintype I] {Y : Kernel (↥(box (Survey.extentBox m j)) → A) I}
    (hu : Y.Uses ↑(Layout.cover m N R t j i k)) :
    Y.Housed P p₀ n₀ := by
  intro f σ τ hστ
  apply hu.inside P f
  intro x hx
  apply hστ
  rw [mem_coe,mem_box_norm,← sub_eq_neg_add]
  exact (le_add_of_nonneg_right zero_le_one).trans
    ((h.schedule.mark i k hk).room.raw (Layout.alignment hF he hf i k) hx)

include hf hF he in
theorem mark_housed (hk : k < (Contact.form t).2.2 i + 1) :
    (h.mark hk).Housed P p₀ n₀ := by
  apply h.cover_housed P hf hF he hk
  exact (sample_uses _).mono fun _ hx => (Layout.sides h.interior hx).1

include hf hF he in
theorem children_housed (i : Chain (Contact.form t)) :
    (h.children i).read.Housed P (Layout.physical T B t i) (e₀ (.inr i)) := by
  have hu := h.cover_housed P hf hF he (i := i) (k := 0) (Nat.succ_pos _)
    ((h.childBundle i).uses.mono fun _ hx => Layout.nested hx)
  rw [Cut.Lattice.wall,pow_zero,one_mul] at hu
  exact hu

include hf hF he in
theorem previous_housed (hk : k+1 < (Contact.form t).2.2 i + 1) :
    (h.mark (show k < (Contact.form t).2.2 i + 1 by omega)).Housed P p₀
      (Cut.Lattice.wall R T B (scene t) i (k+1)) :=
  h.cover_housed P hf hF he hk ((h.previous hk).uses.mono fun _ hx => Layout.nested hx)

end Entry.Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
