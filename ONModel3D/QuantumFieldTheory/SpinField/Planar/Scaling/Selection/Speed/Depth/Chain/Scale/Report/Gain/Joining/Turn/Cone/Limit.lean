module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cone.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cone.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Growth

/-! At each fixed layer, every finite support and every correction site converge in their original Banach norms. No bound on the radius of the top cube is required. -/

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

theorem vector_limit (x : Site) :
    Tendsto (fun N => Y.vector (stop N) t (c,some (box (Experiment.reach m N (k₀ N)))) x) atTop
      (𝓝 (Y.vector full t (c,none) x)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (quarter_limit Y.costBound))
  filter_upwards [reach_contains g.geometry,cone_eventually g.geometry {x} 0] with N hn hx
  exact Y.vector_error c (hn (k₀ N)) h₀ ha (hx x (Finset.mem_singleton_self x)) ht

theorem support_limit (ℓ : ℕ) (X : Finset Site) :
    let V := Bundle.view X₀.F u r (q^2) X
    Tendsto (fun N => V (Y.array (stop N) t (c,some (box (Experiment.reach m N (k₀ N)))) ℓ)) atTop
      (𝓝 (V (Y.array full t (c,none) ℓ))) := by
  intro V
  rcases Finset.eq_empty_or_nonempty X with rfl|hx
  · have he : Bundle.view X₀.F u r (q^2) ∅ = 0 := by simp [Bundle.view]
    simp only [V,he,_root_.zero_apply]
    exact tendsto_const_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (quarter_limit
      (4*(Bundle.weight (q^2) X)⁻¹*Acceleration.price (P+1) Y.cost*
        Acceleration.rate (B^(a+n)) D d ^ ℓ)))
  filter_upwards [reach_contains g.geometry,cone_eventually g.geometry X ℓ,
    eventually_ge_atTop (4*ℓ)] with N hn hX hL
  exact Y.graph_error c (hn (k₀ N)) h₀ ha (by omega) hx hX ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
