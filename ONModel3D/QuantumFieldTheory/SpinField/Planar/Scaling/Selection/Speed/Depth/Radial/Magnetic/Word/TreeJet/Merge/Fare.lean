module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compute the charge of the complete root from its finite input law,
then pay for each branch separately at its own physical output wall. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    (Q : Model (↥(box (Survey.extentBox m j)) → A))
    (hq : ∀ x, Q.base x = entries ((reader P).draw ν) (box (Survey.extentBox m j)) x)

private theorem fare_le {X I : Type} [Fintype X] [Fintype I] (M : Model X)
    (Y : Kernel X I) (k : ℕ) (r : ℝ) (f : I → Direction) (g : I → ℝ)
    (h : ∀ i, testNorm k r (f i) ≤ g i) :
    M.fare Y k r f ≤ M.mass (fun x => ∑ i, Y.prob x i * g i) := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i)
    (M.charge_nonneg Y i)).trans_eq ?_
  simp only [Model.charge,Model.mass,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

include hf hF he hq in
theorem root_fare (hc : Merge.Cost C) (hν : IsFreeBoundaryState betaChi ν)
    (k : ℕ) (r : ℝ) (f : ∀ v : ↥(group t none), Output A (U₀ v) → Direction)
    (out : ↥(group t none) → ℕ) :
    Q.fare h.root.read k r (fun z => ∏ v, f v (z v)) ≤
      C^(group t none).card *
        ∏ v : ↥(group t none),
          ((h.lastKernel v).reference P (y₀ v-z₀) (r₀ v) (out v)).mass k r (f v) := by
  refine le_trans ?_ (h.root_cost P hf hF he Q hq hc hν (fun v y => testNorm k r (f v y))
    (fun _ _ => apply_nonneg ..) out)
  exact fare_le Q h.root.read k r _ _ fun z =>
    WordJet.prod_le (test_one k r).le univ (fun v => f v (z v)) (fun _ _ => le_rfl)

end Entry.Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
