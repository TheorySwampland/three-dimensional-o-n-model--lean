module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Coupling.Row
import Mathlib.Tactic.NormNum

/-! A finite threshold atom can be used directly on any common
realization. The squared discrepancy equals the absolute discrepancy,
including when the limiting atom has zero mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

def flag (u : ℕ → Cut) {j : ℕ} (q : Row j) (ω : Field 2) : ℝ :=
  if Planar.Recovery.Cell.read u j ω = q then 1 else 0

theorem flag_test (u : ℕ → Cut) {j : ℕ} (q : Row j) :
    Stress.Fixed.Gap.Report.Test (flag u q) 1 := by
  refine ⟨Measurable.ite (Planar.Recovery.Cell.measurable_read u j (measurableSet_singleton q))
    measurable_const measurable_const,?_⟩
  intro ω
  unfold flag
  split <;> norm_num

theorem discrepancy {μ : FieldLaw 2} (r : Realization ρ.toMeasure ν.toMeasure μ π G F)
    (h : Recovery.Block.Generates U μ u) (q : Row j) :
    Vanishes ρ.toMeasure (fun i x => flag u q (F i (π i x)) - flag u q (G x)) := by
  refine ⟨fun i =>
    (((flag_test _ q).comp ((r.measurable i).comp (r.mesh i).measurable)).integrable _).sub
      (((flag_test _ q).comp r.field.measurable).integrable _),?_⟩
  have ht := Recovery.Block.Union.Coupling.row_of_tests
    (F := fun i => F i ∘ π i) (fun i => (r.measurable i).comp (r.mesh i).measurable)
    r.field.measurable r.field.map_eq h (fun i => r.limit (u i).test) j
    (fun x => if x = q then 1 else 0)
  refine ht.congr' (.of_forall fun i => integral_congr_ae (.of_forall fun x => ?_))
  simp only [Function.comp_apply,flag]
  split <;> split <;> norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! On the physical realization the translated and zoomed field
is again a realization of the normalized law. Each test is pulled
back by a single fixed linear map. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

def centeredTest (Δ : ℝ) (m R : ℕ) (v : Site) (f : SpinTest 2) :=
  ((width R:ℝ)^3 / (width R:ℝ)^Δ)⁻¹ •
    (Dilation.pull (reciprocalWidth R) f).compSubConstCLM ℝ (embed (width m • v))

theorem centered_apply (ω : Field 2) (f : SpinTest 2) :
    center Δ m R v ω f = ω (centeredTest Δ m R v f) := by
  rw [centeredTest,map_smul]
  rfl

theorem centered (hΔ : Stress.ConformalLaw Q Δ)
    (h : Realization ρ.toMeasure ν.toMeasure (normalizedLaw Q) π G F)
    (m R : ℕ) (v : Site) :
    Realization ρ.toMeasure ν.toMeasure (normalizedLaw Q) π (center Δ m R v ∘ G)
      (fun i => center Δ m R v ∘ F i) := by
  have hc := center_preserving hΔ m R v
  refine ⟨h.mesh,hc.comp h.field,fun i => hc.measurable.comp (h.measurable i),?_⟩
  intro f
  simp only [Function.comp_apply,centered_apply]
  exact h.limit _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
