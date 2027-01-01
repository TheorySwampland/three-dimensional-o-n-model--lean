module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the truncated series norm pointwise under each branch reference.
The comparison has no coefficient-counting loss. -/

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

variable {p : Option (Branch (Contact.form t))} {C : ℝ}
local notation "Y₀" => h.familyAt P hf hF he

include hf hF he in
theorem children_mass (hc : Merge.Cost C)
    (i : Chain (Contact.form t)) (k : ℕ) (r : ℝ)
    (f : ∀ v : ↥(group t (some (.inr i))), Output A (U₀ v) → Direction)
    (out : ↥(group t (some (.inr i))) → ℕ) (n : ℕ) :
    ((h.children i).read.reference P (Layout.physical T B t i) (e₀ (.inr i)) n).mass k r
        (fun z => ∏ v, f v (z v)) ≤
      C^(group t (some (.inr i))).card *
        ∏ v : ↥(group t (some (.inr i))),
          ((h.lastKernel v).reference P (y₀ v-z₀) (r₀ v) (out v)).mass k r (f v) := by
  refine le_trans ?_ (h.children_cost P hf hF he hc i (fun v y => testNorm k r (f v y))
    (fun _ _ => apply_nonneg ..) out n)
  exact Scalar.Charge.mean_mono _ fun z =>
    WordJet.prod_le (test_one k r).le univ (fun v => f v (z v)) (fun _ _ => le_rfl)

end Entry.Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
