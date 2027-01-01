module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Target

/-! Both the observed tilt and its infinite-volume target use the very same analytic curve. -/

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

open Reference Reflect.Readout Translation Metric
open Atlas (probe probe_bound)

def target (c : Inputs o) (w : Word A m) :=
  Y.branch.curve.path.tilt (Acceleration.Order.read (c,none) (probe (z := z) 0 w)) full

variable [MeasurableSpace A]

def observation (base : Letters (Word A m)) (zone : Finset Site) (c : Inputs o) :
    Observation Y.branch.curve.path (Word A m) (max T 0) :=
  Y.branch.observe base zone (c,some zone) (probe (z := z))
    (le_max_right T 0) (probe_bound (z := z))

def trial (base : Letters (Word A m)) (zone : Finset Site) (c : Inputs o) (m₀ : ℕ → Bool) :
    Tilt (Word A m) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  exact (Y.observation base zone c).trial m₀

theorem trial_at (base : Letters (Word A m)) {zone : Finset Site} {x : Site}
    (hx : x ∈ zone) (c : Inputs o) (m₀ : ℕ → Bool) (w : Word A m) :
    (Y.trial base zone c m₀).u x w =
      Y.branch.curve.path.tilt (Acceleration.Order.read (c,some zone) (probe (z := z) x w)) m₀ := by
  change Y.branch.curve.path.tilt (if x ∈ zone then
    Acceleration.Order.read (c,some zone) (probe (z := z) x w) else 0) m₀ = _
  rw [ite_eq_left hx]

theorem trial_real (ht : Y.Controlled t) (base : Letters (Word A m))
    {zone : Finset Site} {x : Site} (hx : x ∈ zone) (c : Inputs o) (m₀ : ℕ → Bool)
    (w : Word A m) :
    (Y.trial base zone c m₀).u x w t =
      (z.Y.probe w (Y.vector m₀ t (c,some zone) x):ℂ) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  exact Y.branch.observe_real base (c,some zone) (probe (z := z)) (le_max_right T 0)
    (probe_bound (z := z)) hx w m₀ ht.1.disk

theorem trial_weight (ht : Y.Controlled t) (base : Letters (Word A m))
    {zone : Finset Site} {x : Site} (hx : x ∈ zone) (c : Inputs o) (m₀ : ℕ → Bool)
    (w : Word A m) :
    1 + (Y.trial base zone c m₀).u x w t =
      (tilt X₀ z (Y.vector m₀ t (c,some zone)) x w:ℂ) := by
  rw [Y.trial_real ht base hx c m₀ w,tilt,Complex.ofReal_add,Complex.ofReal_one]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
