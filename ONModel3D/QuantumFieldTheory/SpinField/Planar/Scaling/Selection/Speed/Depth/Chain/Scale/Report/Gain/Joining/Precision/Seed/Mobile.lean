module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Physical

/-! The branch, channel and menu determine one price. After that choice
the full kernel may be taken at the actual Taylor center. -/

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
theorem moving_stationary (w : Lag.Collar X₀.F u r (r*δ/10) a)
    (hd : Euclidean.BlockDepth X₀ w M m n C P D)
    (hz : Z.Branch (Orbit.project ρ) Y U) (hη : Z.η = θ) (hb : Z.op.base = X₀.base) :
    ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
      ∀ (K : Word A m → Law A) (p₀ : Law A) (Q₀ : Word A m → E₀)
        (curve : ℝ → Table.Map X₀.F.Tone), curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
      let J := letterColumn X₀ z K p₀ Q₀
      let W := fun t i => Shrink.push ℓ g.small g.protect θ (U (curve t) i)
      ∃ L > (0:ℝ), ∀ K₀ α : ℝ, ∃ R > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ),
        ∀ I : Rooted X₀.F (r*(1/2+δ)) r H η θ K₀,
          RealizedAt X₀ z g D hp I curve J (W 0) (W t) (rowPrice z.source J L) L α R t := by
  filter_upwards [moving X₀ z g w hd] with q hq
  obtain ⟨hp,hq⟩ := hq
  refine ⟨hp,?_⟩
  intro K p₀ Q₀ curve h₀ ha J W
  have hc := h₀.trans hb.symm
  obtain ⟨L,hL,ht⟩ := Shrink.stationary_rows ℓ g.small g.protect hz hη curve hc ha
    (Euclidean.source X₀ z g) z.source J (fun _ => rfl) (letterColumn_sum X₀ z K p₀ Q₀)
  refine ⟨L,hL,fun K₀ α => ?_⟩
  obtain ⟨R,hR,hr⟩ := hq K₀ (rowPrice z.source J L) L α curve h₀ ha
  refine ⟨R,hR,?_⟩
  filter_upwards [ht,hr] with t h₁ h₂ I
  refine h₂ I J (W 0) (W t) ?_
  have he : W 0 = fun i => Shrink.push ℓ g.small g.protect θ (U Z.op.base i) := by
    simp only [W,hc]
  rw [he]
  exact h₁

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
