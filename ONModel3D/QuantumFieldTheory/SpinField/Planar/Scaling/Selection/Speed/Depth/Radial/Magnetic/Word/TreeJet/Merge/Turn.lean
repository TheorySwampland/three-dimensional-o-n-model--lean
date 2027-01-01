module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Finite.Scaled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The entire next annular probability is measurable outside the
preceding wall. The common physical center need not be an ancestor. -/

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

include hf hF he in
theorem next_outside (hk : k+1 < (Contact.form t).2.2 i + 1)
    (o : Output A (Layout.wall m N R t j i (k+1))) :
    DependsOn ((h.mark hk).recentered P p₀ o) (box n₀ : Set Site)ᶜ := by
  have hu : (h.mark hk).Uses ↑(Layout.shell K N R t j i (k+1)) :=
    sample_uses ((h.schedule.mark i (k+1) hk).within h.interior)
  have hd : DependsOn ((h.mark hk).obs P o)
      ↑(Block.region 0 L (Layout.shell K N R t j i (k+1))) :=
    hu.obs P (fun _ hi => Block.tile_subset hi) o
  intro σ τ hστ
  apply hd
  intro x hx
  apply hστ
  change -p₀ + x ∉ box n₀
  rw [← sub_eq_neg_add]
  exact Layout.advance_support hf hF he (h.schedule.mark i _ hk).room h.interior hx

include hf hF he in
theorem mark_remote (hk : k+1 < (Contact.form t).2.2 i + 1)
    (o : Output A (Layout.wall m N R t j i (k+1))) :
    DependsOn ((h.mark hk).recentered P p₀ o) (box (n₀-1) : Set Site)ᶜ :=
  (h.next_outside P hf hF he hk o).mono (Set.compl_subset_compl.mpr
    (coe_subset.mpr (Critical.Cut.box_subset (Nat.sub_le _ _))))

end Entry.Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
