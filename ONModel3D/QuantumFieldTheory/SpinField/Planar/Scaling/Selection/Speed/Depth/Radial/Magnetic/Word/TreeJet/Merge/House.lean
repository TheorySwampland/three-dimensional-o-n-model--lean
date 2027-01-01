module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Report inputs fit the true branch cubes, with a full boundary layer
to spare. This supports every bounded observation of the output. -/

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

include h hF he in
theorem leg_aligned (l : Diagram.Leg (Contact.form t)) :
    let a := Layout.point b t j (.inl l)
    Layout.Aligned L (Layout.diameter ρ a) (r₀ (.inl l)) a.1 (y₀ (.inl l) - z₀) := by
  intro a
  refine ⟨endpoint_distance hF he l,?_⟩
  have hρ : ρ.val ≤ R.val := by linarith only [h.sensor,show 0 < ρ.val from ρ.property]
  have hd : Layout.diameter ρ a ≤ Layout.diameter R a :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
  have hi := (Nat.mul_le_mul_left (width L) hd).trans
    (Layout.satellite_le R b j (u := .inl l) (t := t) (by trivial) he)
  rw [Tree.exitAt,Diagram.Lattice.extra,pow_zero,one_mul]
  exact Nat.mul_le_mul (by decide : 3 ≤ 4) hi

include h hf hF he in
theorem terminal_inside (v : Branch (Contact.form t)) {x : Site}
    (hx : x ∈ Block.region 0 L (support K (U₀ v))) :
    ‖x - (y₀ v - z₀)‖ + 1 ≤ r₀ v := by
  have hs {n d r : ℕ} {p y : Site} (hr : Layout.Room m n d)
      (ha : Layout.Aligned L d r p y) (hq : x ∈ Block.region 0 L (support K (Layout.report m n d p))) :
      ‖x-y‖+1 ≤ r :=
    hr.raw ha (Block.mem_region.mpr
      (Layout.inputs_sides h.interior (Block.mem_region.mp hq)).1)
  cases v with
  | inl l => exact hs (h.schedule.leg (.inl l) (by trivial)).room (h.leg_aligned hF he l) hx
  | inr i =>
    let k := (Contact.form t).2.2 i
    exact hs (h.schedule.mark i k (Nat.lt_succ_self _)).room (Layout.alignment hF he hf i k) hx

include hf hF he in
theorem housed (v : Branch (Contact.form t)) :
    (h.lastKernel v).Housed P (y₀ v - z₀) (r₀ v) := by
  intro f σ τ hστ
  apply (sample_uses (h.last v).within).inside P f
  intro x hx
  apply hστ
  rw [mem_coe,mem_box_norm,← sub_eq_neg_add]
  exact (le_add_of_nonneg_right zero_le_one).trans (h.terminal_inside hf hF he v hx)

end Entry.Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
