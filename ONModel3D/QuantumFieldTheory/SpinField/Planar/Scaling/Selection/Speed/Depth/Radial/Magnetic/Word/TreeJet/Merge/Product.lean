module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match the translated branch product pointwise with one common
letter sample. Every shift uses the same global origin. -/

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

theorem product_cost
    (f : ∀ v : ↥(group t p), Output A (U₀ v) → ℝ) (hp : ∀ v x, 0 ≤ f v x)
    (out : ↥(group t p) → ℕ) :
    ∏ v ∈ group t p, Tree.cost (Y₀ f) v =
      ∏ v : ↥(group t p), ((h.lastKernel v).reference P (y₀ v - z₀) (r₀ v) (out v)).mean (f v) := by
  rw [← (group t p).prod_attach]
  refine prod_congr rfl fun v _ => ?_
  rw [Kernel.reference_pos _ _ _ (hf.exit_pos v) _ _ (hp v)]
  change prediction ((h.lastKernel v).shifted P (y₀ v - z₀) (extend f v.val)) _ = _
  rw [extend_apply]

theorem product_value
    (D : Set Site)
    (H : Family K j (cost N j) S₀ D (fun v : ↥(group t p) => U₀ v))
    (f : ∀ v : ↥(group t p), Output A (U₀ v) → ℝ)
    (a : Site) (σ : Ω) :
    ∏ v ∈ group t p, (Y₀ f v).val (StatisticalMechanics.shift (y₀ v-a) σ) =
      H.read.value P (fun z => ∏ v, f v (z v)) (StatisticalMechanics.shift (z₀-a) σ) := by
  rw [← (group t p).prod_attach,H.value P f,Finset.prod_apply]
  refine prod_congr rfl fun v _ => ?_
  change (h.lastKernel v).shifted P (y₀ v-z₀) (extend f v.val)
    (StatisticalMechanics.shift (y₀ v-a) σ) = _
  rw [extend_apply,Kernel.shifted,Function.comp_apply]
  exact congrArg ((h.lastKernel v).value P (f v))
    (show StatisticalMechanics.shift (-(y₀ v-z₀)) (StatisticalMechanics.shift (y₀ v-a) σ) =
      StatisticalMechanics.shift (z₀-a) σ by
      funext x
      simp only [StatisticalMechanics.shift]
      exact congrArg σ (by abel))

theorem merge_eq (i : Chain (Contact.form t))
    (f : ∀ v : ↥(group t (some (.inr i))), Output A (U₀ v) → ℝ) :
    (Tree.merge hf (.inr i) (Y₀ f)).val =
      (h.children i).read.shifted P (Layout.physical T B t i) (fun z => ∏ v, f v (z v)) := by
  funext σ
  change ∏ v ∈ Tree.kids F.protect B (scene t) (.inr i), (Y₀ f v).val
    (StatisticalMechanics.shift (y₀ v-y₀ (.inr i)) σ) = _
  rw [Tree.kids,children_eq hF,h.product_value P hf hF he _ (h.children i) f,
    Kernel.shifted,Function.comp_apply,Layout.physical,neg_sub]

end Entry.Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
