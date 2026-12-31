module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Direction

/-! Use the lift of a period direction at the stronger width. The vacuum
formula here is the actual pairing of the full local column on that
direction, with the same curve as the trial. -/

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


variable {τ : Type} [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {P₀ : Tuning κ} {N₀ : ℕ} {V : Flow.Family → ℝ} {hw' : η.val < θ.val}
    {K : Word A m → Law A} {U : Table.Map X₀.F.Tone → A → Mass X₀.F u}

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Prepared.periodic (a₀ : Prepared X₀ z g n D hw' K U)
    (s₀ : X₀.F.Solvable τ P₀ N₀ X₀.o V) (d₀ : s₀.PeriodData) (S : (τ → ℝ) →L[ℝ] κ → ℝ) :
    ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
      ∀ (p₀ : Law A) (Q₀ : Word A m → E₀) (curve : ℝ → Table.Map X₀.F.Tone),
        curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
      let J := letterColumn X₀ z K p₀ Q₀
      let y := X₀.F.widen η.val θ.val ∘ curve
      let W := fun t i => Shrink.push ℓ g.small g.protect θ (U (y t) i)
      ∃ L > (0:ℝ), ∀ (T₀ : ℝ) (hT : 1 ≤ T₀) (v : ℝ → Fin N₀ → ℝ), AnalyticAt ℝ v 0 →
        (∀ᶠ t in 𝓝 (0:ℝ), Joint.Change.power s₀ θ (y t) (v t) = v t) →
        let G := Start.Local.lifted (θ := θ) s₀ S y v
        let f := fun t => Start.Local.weights h X₀.c X₀.o (y t) (G t)
        Integrated X₀ z g D hp curve J (W 0) W (rowPrice z.source J L) L hw'
          (Start.Local.mesh g X₀.h X₀.c hT) f ∧
        (∀ t i, (f t).1 i = ∑ j, G t j * X₀.F.ends.right j i) ∧
        ∀ᶠ t in 𝓝 (0:ℝ), (f t).2 =
          Slot.pairing h.fit.one h.upper θ Flow.vacant X₀.o (y t)
            (Joint.Change.localColumn s₀ h X₀.c S (y t) (v t)) := by
  filter_upwards [a₀] with q hq
  obtain ⟨hp,hq⟩ := hq
  refine ⟨hp,?_⟩
  intro p₀ Q₀ curve h₀ ha J y W
  obtain ⟨L,hL,ht⟩ := hq p₀ Q₀ curve h₀ ha
  refine ⟨L,hL,?_⟩
  intro T₀ hT v hv hf G f
  have hy : AnalyticAt ℝ y 0 := ((X₀.F.widen η.val θ.val).analyticAt _).comp ha
  have hb : y 0 = X₀.F.slice X₀.o θ.width := by
    rw [show y 0 = X₀.F.widen η.val θ.val (curve 0) from rfl,h₀]
    exact X₀.F.slice_widen X₀.stable η θ hw
  exact ⟨ht T₀ hT G (Start.Local.lifted_analytic s₀ S hb hy hv),
    fun t i => Start.Local.amplitude_apply _ (G t) i,
    Start.Local.period_near s₀ h X₀.c S d₀ hb hy v hf⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
