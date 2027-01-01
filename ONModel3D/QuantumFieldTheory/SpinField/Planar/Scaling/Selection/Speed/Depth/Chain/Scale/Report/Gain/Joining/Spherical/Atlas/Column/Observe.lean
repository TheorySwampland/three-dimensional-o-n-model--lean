module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Product

/-! Evaluation on the actual injected coordinate at every occupied
site. The product may involve an arbitrary finite collection of cells. -/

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
    (T : Table.Map (S → Local X.F u))

def Represents : Prop := ∀ y : S → Local X.F u, (∀ i, Plain (y i).val) →
  (∏ i, Slot.price X.F η.val (y i).val) * T y = φ (∏ i : S, s.deck m i (y i).val)

theorem observed (ha : Mark.Agrees φ A Δ) (hs : Mobius.Table.Symmetric A)
    (hφ : Mark.Similar φ) (hT : Represents s m S φ T)
    (hμ : FirstZero.RegularLaw μ) (hm : RepresentsCompactMoments μ A)
    (x : Fin (s.count m) → L) :
    N.eval _ (Experiment.product (fun i : S => c.injection Δ (x i))) T =
      ∑ a : S → Index Q Δ p, reading ((c.instrument s hc).grid m) μ S a *
        Expansion.weight (fun i j => c.coefficient j (x i)) S a := by
  have hr : ReadsSites s m S φ (Experiment.reader T) :=
    fun y hy => (Experiment.read_atom T y).trans (hT y hy)
  change Experiment.reader T (fun i : S => c.injection Δ (x i)) = _
  simp_rw [injection_apply]
  rw [Precision.Chart.graph_sum (J := fun _ => Index Q Δ p) (Experiment.reader T)
    (fun _ j => (c.probes j).2.mass Δ) (fun i j => c.b.repr (x i) j)]
  refine sum_congr rfl fun a _ => ?_
  rw [c.identity s hc m S a φ _ ha hs hφ hr (Experiment.tested T) hμ hm,mul_comm]
  rfl

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
