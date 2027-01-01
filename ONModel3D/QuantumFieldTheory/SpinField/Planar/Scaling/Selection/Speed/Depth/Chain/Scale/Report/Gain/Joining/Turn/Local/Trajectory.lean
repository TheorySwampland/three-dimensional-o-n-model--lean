module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Stopped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Target

/-! Install a single fixed insertion law for all test radii, stopping depths and supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (tilt Inputs Program)
open Precision.Seed Precision.Seed.Bare Precision.Seed.Bare.Rooted
open Acceleration.Menu (Column Signal)

variable {κ : Type} {η θ : Wide} {r u C : ℝ} {n : ℕ} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable {K : ℝ}
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    (curve : ℝ → Table.Map X₀.F.Tone)
    (J : A → (low Q Δ p) →L[ℝ] (Space X₀.F (r/2) r {0})) (U : A → (Space X₀.F (r/2) r {0})) (W : ℝ → A → (Space X₀.F (r/2) r {0})) (K₁ K₂ α : ℝ)

local notation "L" => allowance θ (K₁+K₂)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


variable (w : Collar X₀.F u r (r*δ/10) a) (hd : Euclidean.BlockDepth X₀ w M m n C P D)
    (hD : Ready X₀ z w n P D)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (rows : ∀ᶠ t in 𝓝 (0:ℝ), Precision.Seed.Rows (Euclidean.source X₀ z g) (along J)
      (fun _ => U) (fun _ => W t) K₁ K₂ t)

include hd hD h₀ ha rows in
theorem trajectory :
    let trial := Euclidean.constant (I.system C L g.geometry.positive.le)
    ∃ Y : Panel X₀ z g trial hp curve M P D,
      ∀ α, ∀ᶠ t in 𝓝 (0:ℝ), TaggedAt X₀ z g hp I curve J U W K₁ K₂ α Y () t ∧
        ∀ N R, StoppedAt X₀ z g hp I curve J U W K₁ K₂ α Y () N R t := by
  intro trial
  obtain ⟨cv⟩ := Euclidean.constant_cover X₀ z g (I.system C L g.geometry.positive.le) hp.one
  obtain ⟨Y⟩ := Local.choose X₀ z g trial hp curve w hd hD h₀ ha cv
  refine ⟨Y,fun α => ?_⟩
  filter_upwards [labelled_branch X₀ z g hp curve J U W K₁ K₂ α w hd h₀ ha rows Y K,
    finite_branch X₀ z g hp curve J U W K₁ K₂ α h₀ ha rows Y K] with t hu hv
  exact ⟨hu () I rfl,hv () I rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
