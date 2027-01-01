module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Driven

/-! Specialize the common analytic price to the chosen curve
and its analytic signed coefficient vector. -/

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
    {M a m n ℓ : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A] [MeasurableSpace A]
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

open Acceleration.Start.Local (Coefficients)

variable {hw' : η.val < θ.val} {c : ℝ}
    {K : Word A m → Law A} {U : Table.Map X₀.F.Tone → A → Mass X₀.F u}
    {y : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

def AnalyticDrive (M n : ℕ) (P D : ℝ) (hw' : η.val < θ.val) (K : Word A m → Law A)
    (U : Table.Map X₀.F.Tone → A → Mass X₀.F u)
    (hc : 1 ≤ c) (y : ℝ → Table.Map X₀.F.Tone) (f : ℝ → Coefficients.Values X₀.F) : Prop :=
  let y' := X₀.F.widen η.val θ.val ∘ y
  let W := fun t i => Shrink.push ℓ g.small g.protect θ (U (y' t) i)
  ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
    ∀ (p₀ : Law A) (Q₀ : Word A m → E₀),
    let J := letterColumn X₀ z K p₀ Q₀
    ∃ L > (0:ℝ), ∀ (T₀ : ℝ) (hT : 1 ≤ T₀),
      Charge X₀ z g hp y J (W 0) W (rowPrice z.source J L) L hw'
        (Start.Local.mesh g X₀.h X₀.c hT) hc M P D f

theorem AnalyticPrice.drive (h₀ : AnalyticPrice X₀ z g M n P D hw' K U) (hc : 1 ≤ c)
    (hy : y 0 = X₀.base) (ha : AnalyticAt ℝ y 0)
    {f : ℝ → Coefficients.Values X₀.F} (hf : AnalyticAt ℝ f 0) :
    AnalyticDrive X₀ z g M n P D hw' K U hc y f := by
  filter_upwards [h₀] with q hq
  obtain ⟨hp,hq⟩ := hq
  refine ⟨hp,?_⟩
  intro p₀ Q₀ J
  obtain ⟨L,hL,hr⟩ := hq p₀ Q₀ y hy ha
  exact ⟨L,hL,fun T₀ hT => hr T₀ hT c hc f hf⟩

theorem AnalyticDrive.driven {hc : 1 ≤ c} {f : ℝ → Coefficients.Values X₀.F}
    (hp : AnalyticDrive X₀ z g M n P D hw' K U hc y f) :
    Driven X₀ z g n D hw' K U hc y f := by
  filter_upwards [hp] with q hq
  obtain ⟨hp,hq⟩ := hq
  refine ⟨hp,?_⟩
  intro p₀ Q₀ J
  obtain ⟨L,hL,hr⟩ := hq p₀ Q₀
  exact ⟨L,hL,fun T₀ hT => (hr T₀ hT).compensated⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
