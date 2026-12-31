module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Integrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Vacuum

/-! The mesh and the stationary branch determine the two widths of one
trial. The arm amplitudes and vacuum subtraction are computed on the
same magnetic curve with the same vector of template coefficients. -/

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
set_option maxHeartbeats 1000000 in
theorem inward_trial (w : Lag.Collar X₀.F u r (r*δ/10) a)
    (hd : Euclidean.BlockDepth X₀ w M m n C P D) (hw' : η.val < θ.val)
    (hz : Z.Branch (Orbit.project ρ) Y U) (hη : Z.η = θ)
    (hb : Z.op.base = X₀.F.slice X₀.o θ.width) :
    ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
      ∀ (K : Word A m → Law A) (p₀ : Law A) (Q₀ : Word A m → E₀)
        (curve : ℝ → Table.Map X₀.F.Tone), curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
      let J := letterColumn X₀ z K p₀ Q₀
      let y := X₀.F.widen η.val θ.val ∘ curve
      let W := fun t i => Shrink.push ℓ g.small g.protect θ (U (y t) i)
      ∃ L > (0:ℝ), ∀ (T₀ : ℝ) (hT : 1 ≤ T₀) (v : ℝ → κ → ℝ), AnalyticAt ℝ v 0 →
        Integrated X₀ z g D hp curve J (W 0) W (rowPrice z.source J L) L hw'
          (Start.Local.mesh g X₀.h X₀.c hT) (fun t => Start.Local.weights h X₀.c X₀.o (y t) (v t)) := by
  filter_upwards [strong_trial X₀ z g w hd hz hη hb] with q hq
  obtain ⟨hp,hq⟩ := hq
  refine ⟨hp,?_⟩
  intro K p₀ Q₀ curve h₀ ha J y W
  obtain ⟨L,hL,ht⟩ := hq K p₀ Q₀ curve h₀ ha
  have hy : AnalyticAt ℝ y 0 := ((X₀.F.widen η.val θ.val).analyticAt _).comp ha
  exact ⟨L,hL,fun T₀ hT v hv => integrate X₀ z g D hp curve J (W 0) W (rowPrice z.source J L)
    L hw' (Start.Local.mesh g X₀.h X₀.c hT) _
    (Start.Local.weights_analytic h X₀.c X₀.o hy hv) ht⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
