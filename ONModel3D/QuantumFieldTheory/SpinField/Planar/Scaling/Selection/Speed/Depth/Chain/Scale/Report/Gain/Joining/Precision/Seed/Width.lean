module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.StationaryRow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total

/-! The stationary zero-order letters use the stronger table. The steady
reference identity transports the base point along with the curve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (Trajectory Reading tilt)
open Acceleration.Menu (Column Signal)

namespace Bare.Rooted

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n ℓ : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw (Slot.scale X₀.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X₀.F u (Slot.scale X₀.F ℓ).val H δ m a)

local notation "r" => Subtype.val (Slot.scale X₀.F ℓ)
local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Network.Flow.Slot (Mass)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Initial

variable {Θ : Type} [Fintype Θ] {Z : Step X₀.F u Δ σ m A Θ}
    {ρ : Group3 →* Equiv.Perm A} {Y : A → Mass X₀.F u}
    {U : Table.Map X₀.F.Tone → A → Mass X₀.F u}

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 950000 in
theorem strong_rows (hz : Z.Branch (Orbit.project ρ) Y U) (hη : Z.η = θ)
    (hb : Z.op.base = X₀.F.slice X₀.o θ.width)
    (K : Word A m → Law A) (p₀ : Law A) (Q₀ : Word A m → E₀)
    (curve : ℝ → Table.Map X₀.F.Tone) (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    let J := letterColumn X₀ z K p₀ Q₀
    let W := fun t i => Shrink.push ℓ g.small g.protect θ
      (U (X₀.F.widen η.val θ.val (curve t)) i)
    ∃ L > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), Rows (Euclidean.source X₀ z g) (along J)
      (fun _ => W 0) (fun _ => W t) (rowPrice z.source J L) L t := by
  intro J W
  let y := X₀.F.widen η.val θ.val ∘ curve
  have hy : AnalyticAt ℝ y 0 := ((X₀.F.widen η.val θ.val).analyticAt _).comp ha
  have hc : y 0 = Z.op.base := by
    rw [show y 0 = X₀.F.widen η.val θ.val (curve 0) from rfl,h₀,hb]
    exact X₀.F.slice_widen X₀.stable η θ hw
  have he : W 0 = fun i => Shrink.push ℓ g.small g.protect θ (U Z.op.base i) :=
    congrArg (fun x i => Shrink.push ℓ g.small g.protect θ (U x i)) hc
  rw [he]
  exact Shrink.stationary_rows ℓ g.small g.protect hz hη y hc hy
    (Euclidean.source X₀ z g) z.source J (fun _ => rfl) (letterColumn_sum X₀ z K p₀ Q₀)

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
