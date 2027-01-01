module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Compensation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Priced

/-! Pass from the given stationary branch to the analytic trial
using its actual positive-width letter table. -/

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

def AnalyticPrice (M n : ℕ) (P D : ℝ) (hw' : η.val < θ.val) (K : Word A m → Law A)
    (U : Table.Map X₀.F.Tone → A → Mass X₀.F u) : Prop :=
    ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
      ∀ (p₀ : Law A) (Q₀ : Word A m → E₀)
        (curve : ℝ → Table.Map X₀.F.Tone), curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
      let J := letterColumn X₀ z K p₀ Q₀
      let y := X₀.F.widen η.val θ.val ∘ curve
      let W := fun t i => Shrink.push ℓ g.small g.protect θ (U (y t) i)
      ∃ L > (0:ℝ), ∀ (T₀ : ℝ) (hT : 1 ≤ T₀) (c : ℝ) (hc : 1 ≤ c)
        (f : ℝ → Start.Local.Coefficients.Values X₀.F), AnalyticAt ℝ f 0 →
        Charge X₀ z g hp curve J (W 0) W (rowPrice z.source J L) L hw'
          (Start.Local.mesh g X₀.h X₀.c hT) hc M P D f

variable {Θ : Type} [Fintype Θ] {Z : Step X₀.F u Δ σ m A Θ}
    {ρ : Group3 →* Equiv.Perm A} {Y : A → Mass X₀.F u}
    {U : Table.Map X₀.F.Tone → A → Mass X₀.F u}

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 340000 in
theorem analytic_price (w : Lag.Collar X₀.F u r (r*δ/10) a)
    (hd : Euclidean.BlockDepth X₀ w M m n C P D) (hw' : η.val < θ.val)
    (hz : Z.Branch (Orbit.project ρ) Y U) (hη : Z.η = θ)
    (hb : Z.op.base = X₀.F.slice X₀.o θ.width) (K : Word A m → Law A) :
    AnalyticPrice X₀ z g M n P D hw' K U := by
  filter_upwards [Cluster.payment X₀.F η a m H (Real.rpow_pos_of_pos hd.budget.pos (3-d))]
    with q hq
  refine ⟨hq,?_⟩
  intro p₀ Q₀ curve h₀ ha J y W
  obtain ⟨L,hL,hr⟩ := strong_rows X₀ z g hz hη hb K p₀ Q₀ curve h₀ ha
  refine ⟨L,hL,?_⟩
  intro T₀ hT c hc f hf
  exact charge X₀ z g hq curve J (W 0) W (rowPrice z.source J L) L hw'
    (Start.Local.mesh g X₀.h X₀.c hT) hc w hd h₀ ha hr hf

theorem AnalyticPrice.priced {hw' : η.val < θ.val} {K : Word A m → Law A}
    (hp : AnalyticPrice X₀ z g M n P D hw' K U) : Priced X₀ z g n D hw' K U := by
  filter_upwards [hp] with q hq
  obtain ⟨hc,hh⟩ := hq
  refine ⟨hc,?_⟩
  intro p₀ Q₀ curve h₀ ha
  obtain ⟨L,hL,hu⟩ := hh p₀ Q₀ curve h₀ ha
  exact ⟨L,hL,fun T₀ hT c hc f hf => (hu T₀ hT c hc f hf).compensated⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
