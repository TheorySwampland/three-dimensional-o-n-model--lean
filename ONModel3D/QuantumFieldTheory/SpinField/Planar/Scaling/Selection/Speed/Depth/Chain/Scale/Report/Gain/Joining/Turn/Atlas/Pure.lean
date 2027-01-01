module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Common

/-! Turning the analytic price for each pure path requires actual samples only on the common accumulating set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations seed_homogeneous)
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Program X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r

open Recovery.Letter.Restart.Symmetry (Group3)
open Acceleration.Start.Local (Placement Coefficients amplitude)
open Precision.Seed.Bare.Rooted (discounted system_covariant)
open Reference
open scoped NNReal
variable [MeasurableSpace A] {β₀ : Group3 →* Equiv.Perm A}
    {b₀ T₀ v₀ c R : ℝ} {r₀ : ℝ≥0}
    (hw' : η.val < θ.val) (p₁ : Start.Local.Placement X₀.F (r*(1/2+δ)) r v₀ T₀ b₀)
    (hc : 1 ≤ c) {f : ℝ → Coefficients.Values X₀.F} (x : Acceleration.Taylor.Center f R r₀)
    {ι : Type*} {l : Filter ι} [l.NeBot] {y : ι → ℝ}
    (hz : Tendsto y l (𝓝[≠] 0))
    (he : ∀ᶠ i in l, ∃ w, Experiment.Price.Fixed X₀.F w ∧ (f (y i)).1 = amplitude X₀.F w)

include hz he in
theorem pure_prices (sp : Flow.Spectrum Q Δ) (L₀ : ℝ)
    (hs : PairedSource sp X₀ z) (hex : Experiment.Price.Exact sp X₀ s h hw z β₀)
    (Y : Atlas X₀ z g (Acceleration.Taylor.pure hw' p₁ hc x C L₀ g.geometry.positive.le)
      hp curve M P D) :
    ∀ᶠ t in 𝓝 (0:ℝ), (∀ v, Turn.Fixed η v → Turn.Fixed η (X₀.arc n (curve t) v)) →
      ∀ (base : ℕ → Letters (Word A m)) (zone : ℕ → Finset Site) (mask : ℕ → ℕ → Bool),
      Experiment.Rotating (fun N => Y.trial (base N) (zone N) () (mask N)) β₀ t := by
  filter_upwards [Y.controlled,Inward.pure_path hw' p₁ hc x C L₀ g.geometry.positive.le hz he]
    with t ht hI hA base zone mask
  exact Y.rotating sp ht (fun _ => ()) hs
    (.of_forall fun _ => system_covariant (discounted hw' p₁ hc (x.values t) H) C L₀
      g.geometry.positive.le)
    (.of_forall fun _ => hI ()) hA hex base zone mask

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
