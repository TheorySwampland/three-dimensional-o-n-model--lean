module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Aggregate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Distinct

/-! Any separately tested realization of the physical unmarked graph
reader agrees on the full packet family with the original magnetic law. -/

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

variable (c : Selected X t) (S : Finset (Fin (s.count m))) (a : S → Index Q Δ p)

variable {A : Critical.Interaction.Kernel 2} (φ : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (f : ContinuousMultilinearMap ℝ (fun _ : S => Mass X.F u) ℝ)

def ReadsSites : Prop := ∀ y : S → Local X.F u, (∀ i, Plain (y i).val) →
    f (fun i => point η (y i)) = φ (∏ i : S, s.deck m i (y i).val)

theorem atomic (ha : Mark.Agrees φ A Δ) (hs : Mobius.Table.Symmetric A)
    (hφ : Mark.Similar φ) (hr : ReadsSites s m S φ f) :
    Atomic t (c.array s hc m S a) A (fun y => f (c.pack s m S a y)) := by
  intro k x hx
  have hp (j) (l : Fin (k j)) : 0 < (c.array s hc m S a j).scale (x j l) :=
    (c.array s hc m S a j).leg.valid.pos _ (mem_closedBall_zero_iff.mpr (hx j l).1)
  dsimp only
  rw [c.grouping s hc m S a k x,hr _ (c.grouped_plain s m S a k x hx),
    ← hφ (origin,windowRadius),c.combined s hc m S a k x hx hp]
  exact tokens t _ k x φ ha hs hp (c.distinct s hc m S a k x hx)

theorem identity (ha : Mark.Agrees φ A Δ) (hs : Mobius.Table.Symmetric A)
    (hφ : Mark.Similar φ) (hr : ReadsSites s m S φ f)
    (hf : ∀ (Y : S → W) (i : S), Tested (fun M => f (Function.update Y i M)))
    (hμ : FirstZero.RegularLaw μ) (hm : RepresentsCompactMoments μ A) :
    f (fun i => (c.probes (a i)).2.mass Δ) = reading ((c.instrument s hc).grid m) μ S a := by
  have he := c.reading_raw s hc m S a (c.pack_separate s m S a f hf)
    hμ hm (c.atomic s hc m S a φ f ha hs hφ hr)
  have hp := f.map_smul_univ (fun i => (c.probes (a i)).2.factor)
    (c.pack s m S a (c.values s hc m S a))
  simp only [smul_eq_mul] at hp
  simp_rw [c.pack_values s hc m S a]
  exact hp.trans he

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
