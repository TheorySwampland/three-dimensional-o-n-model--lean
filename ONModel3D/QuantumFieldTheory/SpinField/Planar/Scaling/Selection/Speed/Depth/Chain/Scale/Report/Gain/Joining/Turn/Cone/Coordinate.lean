module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cone.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Slide

/-! The isolated singleton is recovered by translating the exact singleton view home, then applying the same replacement at all depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations seed_homogeneous)
open scoped Topology

open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass)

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

variable {X₀ z g o hp curve}
variable (Y : Panel X₀ z g o hp curve M P D) {t : ℝ}
    {N ℓ : ℕ} {U : Finset Site}

open Acceleration.Order (graph points Located cone cone_mono)
open Acceleration.Euclidean (seriesAt_base)
variable (c : Inputs o) (k₀ : ℕ → ℕ)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (ht : (t:ℂ) ∈ Metric.ball 0 Y.disk)
open Experiment (reach)
open Acceleration.Order (quarter_limit reach_contains cone_eventually)
include h₀ ha ht

theorem singleton_limit (ℓ : ℕ) (x : Site) :
    Tendsto (fun N => (Y.array (stop N) t (c,some (box (Experiment.reach m N (k₀ N)))) ℓ).1 x) atTop
      (𝓝 ((Y.array full t (c,none) ℓ).1 x)) := by
  have hv := Y.support_limit c k₀ h₀ ha ht ℓ {x}
  have hg := ((Bundle.home (F := X₀.F) (u := u) (r := r) x).continuous.tendsto _).comp hv
  simpa only [Function.comp_def,Bundle.view_one,Bundle.home_move,Support.toSlot_single] using hg

theorem coordinates (ℓ : ℕ) :
    Precision.Circuit.Coordinates q atTop
      (fun N => Bundle.prepare X₀ r n curve t
        (Y.array (stop N) t (c,some (box (Experiment.reach m N (k₀ N)))) ℓ))
      (Bundle.prepare X₀ r n curve t (Y.array full t (c,none) ℓ)) := by
  simp only [Bundle.prepare,Bundle.duplicate_apply]
  exact ⟨Y.support_limit c k₀ h₀ ha ht ℓ,fun x =>
    ((X₀.arc n (curve t)).continuous.tendsto _).comp (Y.singleton_limit c k₀ h₀ ha ht ℓ x)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
