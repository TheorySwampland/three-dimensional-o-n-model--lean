module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same universal branch price controls every true local merge
and the final expectation under the prescribed letter law. -/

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
theorem children_cost (hc : Merge.Cost C)
    (i : Chain (Contact.form t)) (f : ∀ v : ↥(group t (some (.inr i))), Output A (U₀ v) → ℝ)
    (hp : ∀ v x, 0 ≤ f v x) (out : ↥(group t (some (.inr i))) → ℕ) (n : ℕ) :
    ((h.children i).read.reference P (Layout.physical T B t i) (e₀ (.inr i)) n).mean
        (fun z => ∏ v, f v (z v)) ≤
      C^(group t (some (.inr i))).card *
        ∏ v : ↥(group t (some (.inr i))),
          ((h.lastKernel v).reference P (y₀ v-z₀) (r₀ v) (out v)).mean (f v) := by
  rw [Kernel.reference_pos _ _ _ (hf.entry_pos _) _ _ (fun _ => prod_nonneg fun _ _ => hp _ _),
    ← h.merge_eq P hf hF he,← h.product_cost P hf hF he f hp out]
  have hi := (hc hf (Y₀ f)).1 (.inr i)
  rw [Tree.kids,children_eq hF] at hi
  exact hi

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    (Q : Model (↥(box (Survey.extentBox m j)) → A))
    (hq : ∀ x, Q.base x = entries ((reader P).draw ν) (box (Survey.extentBox m j)) x)

include hq in
private theorem mass_shift {I : Type} [Fintype I] (hν : IsFreeBoundaryState betaChi ν)
    (Y : Kernel (↥(box (Survey.extentBox m j)) → A) I) (z : Site) (g : I → ℝ) :
    (∫ σ, Y.value P g (StatisticalMechanics.shift z σ) ∂ν.toMeasure) =
      Q.mass (fun x => ∑ i, Y.prob x i * g i) := by
  rw [Y.value_shift P hν z g]
  exact sum_congr rfl fun x _ => congrArg (fun a => a * ∑ i, Y.prob x i * g i) (hq x).symm

include hq in
set_option maxHeartbeats 650000 in
theorem root_eq (hν : IsFreeBoundaryState betaChi ν)
    (f : ∀ v : ↥(group t none), Output A (U₀ v) → ℝ) :
    Tree.expectation ν F.protect (Y₀ f) =
    Q.mass (fun x => ∑ z, h.root.read.prob x z * ∏ v, f v (z v)) := by
  unfold Tree.expectation
  refine Eq.trans ?_ (mass_shift P Q hq hν h.root.read z₀ (fun z => ∏ v, f v (z v)))
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  unfold Tree.roots Diagram.Forest.roots
  rw [children_eq hF]
  simpa only [sub_zero] using h.product_value P hf hF he _ h.root f 0 σ

include hf hF he hq in
theorem root_cost (hc : Merge.Cost C) (hν : IsFreeBoundaryState betaChi ν)
    (f : ∀ v : ↥(group t none), Output A (U₀ v) → ℝ)
    (hp : ∀ v x, 0 ≤ f v x) (out : ↥(group t none) → ℕ) :
    Q.mass (fun x => ∑ z, h.root.read.prob x z * ∏ v, f v (z v)) ≤
      C^(group t none).card *
        ∏ v : ↥(group t none),
          ((h.lastKernel v).reference P (y₀ v-z₀) (r₀ v) (out v)).mean (f v) := by
  rw [← h.root_eq P hf hF he Q hq hν f,← h.product_cost P hf hF he f hp out]
  have hi := (hc hf (Y₀ f)).2 hν
  rw [Tree.roots,Diagram.Forest.roots,children_eq hF] at hi
  exact (le_abs_self _).trans hi

end Entry.Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
