module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Letters

/-! Identify the projected chart with the joint law used by the
microscopic energy. The map is independent of the observations
and of the release mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)

variable {A U : Type} [Nonempty A] [Nonempty U] {m R L : ℕ} {v : Site}
    {Γ : Finset Site} {D : Layout m}


open UniqueCFT.Report (Law)
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ν : ProbabilityMeasure Ω} {ρ : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {q : Reference.Letters A} {κ δ : ℝ} {P : Sensor A 0 L}
    (hν : IsFreeBoundaryState betaChi ν) (r : Rows D A)
    (t : Balance.Track A ρ J b G) (p : Prices D A)
    (hp : Reported ν q P κ δ) (h : Extract.Plane r P v R)
    (hf : Fits Γ D.region (translation m L v))

local notation "vol" => (r.volume t p hν)
local notation "π" => (chart (A := A) (U := U) h.room hf)
local notation "a₀" => (Extract.field hν r t p hp h)

theorem diagram (g : (vol).Readings) :
    record Γ ∘ Tilt.jointRead ((vol).seed g) (a₀ g).spin v R =
      (π).view ∘ Sample.tape D.region := rfl

set_option maxHeartbeats 800000 in
theorem maps (g : (vol).Readings) :
    (a₀ g).joint.toMeasure.map (record Γ) = (vol).weight.law.map (π).view := by
  change ((vol).paid.map (Tilt.jointRead ((vol).seed g) (a₀ g).spin v R)).map _ = _
  rw [Measure.map_map (record_measurable _) (Tilt.joint_measurable _ (a₀ g).measurable _ _),
    ← (vol).paid_map]
  exact (Measure.map_map (μ := (vol).paid) (π).measurable
    (Sample.measurable_tape (W := D.State A U) D.region)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
