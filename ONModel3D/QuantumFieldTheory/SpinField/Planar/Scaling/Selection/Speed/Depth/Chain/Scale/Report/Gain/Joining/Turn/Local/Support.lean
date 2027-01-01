module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Run

/-! The stopped input and each actual activity vanish outside their own nested physical region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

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

namespace Panel

variable {X₀ z g o hp curve}
variable (Y : Panel X₀ z g o hp curve M P D) {t : ℝ}

open Stress.Fixed.Construction.Mesh.Root
open Precision.Circuit (Supported)
variable {N : ℕ}

theorem supported (ht : Y.Controlled t) (W : ℕ → Finset Site)
    (hw : ∀ j < N, ∀ i, i ∈ W j ↔ Block.index 0 m i ∈ W (j+1)) (c : Inputs o) :
    (∀ i ∉ W 0, Y.vector (stop N) t (c,some (W 0)) i = 0) ∧
    ∀ j ≤ N, Supported q (W j) (Y.array (stop N) t (c,some (W 0)) j) := by
  have hm := Y.moving W hw
  refine hm.coordinate Y.branch ht.1.disk (fun _ _ => graph_closed)
    (fun _ _ => sites_closed) (c,some (W 0)) ?_ ?_
  · intro v hv X hX
    rw [view_outside X₀ z g o hp.one c t v hX]
    have hj : injection X₀ z v = Y.operator.J v := by
      change (Bundle.repeatAlong id z.Y.J v,0) = (Y.d₀.J v,0)
      rw [Y.menu]
    rw [hj]
    exact hm.menu v hv X hX
  intro j hj x hx
  rw [Draw.advance,Multi.substitute,Bundle.prepare,Bundle.duplicate_apply]
  refine supported_run g hp (U := W j) hx ?_ (fun i hi => (hw j hj i).mp hi)
  intro i hi
  change X₀.arc n (curve t) (x.1 i) = 0
  change x.1 i = 0 at hi
  rw [hi,map_zero]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
