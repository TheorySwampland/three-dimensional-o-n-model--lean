module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Observation

/-! The finite tilt uses the measured vector from this same branch. -/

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

namespace Atlas

variable {X₀ z g o hp curve}

variable (F₀ : Atlas X₀ z g o hp curve M P D) {t : ℝ}


def probe (x : Site) (w : Word A m) : Scalar.Test Input :=
  (z.Y.probe w).comp (Bundle.get (fun _ : Site => L) x)

theorem probe_bound (x : Site) (w : Word A m) : ‖probe (z := z) x w‖ ≤ max T 0 :=
  ((z.Y.probe w).opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg (z.Y.probe w))
      (Bundle.get_norm (F := fun _ : Site => low Q Δ p) x)).trans
        ((z.probe w).trans (le_max_left T 0)))

variable [MeasurableSpace A]
open Reference Reflect.Readout Translation

def observation (base : Letters (Word A m)) (zone : Finset Site) (i : Inputs o) :
    Observation F₀.branch.curve.path (Word A m) (max T 0) :=
  F₀.branch.observe base zone i (probe (z := z)) (le_max_right T 0) (probe_bound (z := z))

def trial (base : Letters (Word A m)) (zone : Finset Site) (i : Inputs o) (m₀ : ℕ → Bool) :
    Tilt (Word A m) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  exact (F₀.observation base zone i).trial m₀

theorem trial_real (ht : F₀.Controlled t) (base : Letters (Word A m))
    {zone : Finset Site} {x : Site} (hx : x ∈ zone) (i : Inputs o) (m₀ : ℕ → Bool)
    (w : Word A m) :
    (F₀.trial base zone i m₀).u x w t =
      (z.Y.probe w (F₀.vector m₀ t i x):ℂ) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  exact F₀.branch.observe_real base i (probe (z := z)) (le_max_right T 0)
    (probe_bound (z := z)) hx w m₀ ht.1.disk

theorem trial_weight (ht : F₀.Controlled t) (base : Letters (Word A m))
    {zone : Finset Site} {x : Site} (hx : x ∈ zone) (i : Inputs o) (m₀ : ℕ → Bool)
    (w : Word A m) :
    1 + (F₀.trial base zone i m₀).u x w t =
      (tilt X₀ z (F₀.vector m₀ t i) x w:ℂ) := by
  rw [F₀.trial_real ht base hx i m₀ w,tilt,Complex.ofReal_add,Complex.ofReal_one]

end Atlas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
