module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Observe

/-! The original unmarked array has exactly the prescribed
observation polynomial after expansion by occupied sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)

open Reference.Observation (sine sine_bound)
open Letter.Packet.Field.Plane (mirrorField mirror_apply mirrorTest)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Stress (ConformalLaw)

variable {X t}

open Metric

variable {μ : FieldLaw 2} (s : Resolution) (hc : ConformalLaw μ Δ)
    (m : ℕ)
namespace Selected
open Expansion

variable (c : Selected X t) (S : Finset (Fin (s.count m)))

variable {A : Critical.Interaction.Kernel 2} (φ : Mark.Space ℝ →ₗ[ℝ] ℝ)

    (T : ∀ S : Finset (Fin (s.count m)), Table.Map (S → Local X.F u))

open Reference.Observation

def coordinates : (Fin (s.count m) → L) →ₗ[ℝ] (Fin (s.count m) → Index Q Δ p → ℝ) :=
  LinearMap.pi (fun i => LinearMap.pi (fun j =>
    (c.coefficient j).toLinearMap.comp (LinearMap.proj i)))

def initial (x : Fin (s.count m) → L) :=
  ∑ S ∈ (univ : Finset (Fin (s.count m))).powerset,
    N.eval _ (Experiment.product (fun i : S => c.injection Δ (x i))) (T S)

theorem polynomial (ha : Mark.Agrees φ A Δ) (hs : Mobius.Table.Symmetric A)
    (hφ : Mark.Similar φ) (hT : ∀ S, Represents s m S φ (T S))
    (hμ : FirstZero.RegularLaw μ) (hm : RepresentsCompactMoments μ A)
    (x : Fin (s.count m) → L) :
    c.initial s m T x =
      ((c.instrument s hc).grid m).polynomial μ (c.coordinates s m x) := by
  rw [Expansion.polynomial,initial]
  exact sum_congr rfl fun S _ => c.observed s hc m S φ (T S) ha hs hφ (hT S) hμ hm x

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
