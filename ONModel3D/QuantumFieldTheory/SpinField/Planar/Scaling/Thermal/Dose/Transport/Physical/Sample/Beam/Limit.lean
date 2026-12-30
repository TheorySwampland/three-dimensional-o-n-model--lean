module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam.Square

/-! Track both phases on a supplied realization of the field. The
displacements of the two tests are chosen independently, and use the
original lattice spacing at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics
open Stiffness.Markov (reindex)
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Strong.Mesh (field)
open Planar.Recovery.Plane.Embedding (translate_field shifting_eval)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply)
open Selection.Letter.Packet.Field.Annulus (move)
open Thermal.Exclusion.Wall (Observable)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Thermal.Exclusion.Detection.Positive.Cross.Phase (part part_le)
open Along (flight)
open Sample.Tilt (offset offset_limit)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {Z : Ξ → Field 2}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {M : FieldLaw 2} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {s w t Δ : ℝ} (h : Realizes ν S p u M) (hS : IsRawField S)

open Planar.Recovery.Separation.Transfer (Square)

variable (r : Realization ρ ν.toMeasure M π Z (fun i => field S (probeUnit ν S p) (Window.mesh h i)))

def moving (g : SpinTest 2) (s : ℝ) (i : ℕ) (σ : Ω) : ℝ :=
  Window.normalized h i (flight 2 (offset s (u i)) (reindex (turn 0) σ)) g

def pair (e : Bool) (g f : SpinTest 2) (s w : ℝ) (i : ℕ) (σ : Ω) : ℝ :=
  character e (moving h g s i σ,moving h f w i σ)

include hS in
theorem moving_measurable (g : SpinTest 2) (s : ℝ) (i : ℕ) :
    Measurable (moving h g s i) := by
  have hm := ((lattice_scaled hS (probeUnit ν S p)) (Window.mesh h i)).1
  exact (continuous_eval_const g).measurable.comp (hm.comp
    (((Along.continuous_flight _ _).comp (reindex (turn 0)).continuous).measurable))

include hS in
theorem pair_mem (e : Bool) (g f : SpinTest 2) (s w : ℝ) (i : ℕ) :
    MemLp (pair h e g f s w i) 2 ν.toMeasure :=
  character_mem e (moving_measurable h hS g s i) (moving_measurable h hS f w i)

include hS r

theorem moving_limit (g : SpinTest 2) (s : ℝ) :
    TendstoInMeasure ρ (fun i ξ => moving h g s i (π i ξ)) atTop
      (fun ξ => Z ξ (slot g s)) := by
  have he (i : ℕ) (σ : Ω) : moving h g s i σ =
      move (Planar.Recovery.location (Window.mesh h i) (delay (offset s (u i))))
        (field S (probeUnit ν S p) (Window.mesh h i) σ) (upright g) :=
    shifted hS _ _ σ g _
  simp only [he]
  exact shifting_eval r h.limit.1 (delay_limit h s) (upright g)

theorem pair_square (e : Bool) (g f : SpinTest 2) (s w : ℝ) :
    Square ρ (fun i => pair h e g f s w i ∘ π i) (reading e g f s w ∘ Z) :=
  character_square e
    (fun i => (moving_measurable h hS g s i).comp (r.mesh i).measurable)
    (fun i => (moving_measurable h hS f w i).comp (r.mesh i).measurable)
    ((continuous_eval_const _).measurable.comp r.field.measurable)
    ((continuous_eval_const _).measurable.comp r.field.measurable)
    (moving_limit h hS r g s) (moving_limit h hS r f w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam
end
