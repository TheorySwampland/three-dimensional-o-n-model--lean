module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Derivative

/-! The finite footprint and the unrestricted program start identically on every support in the interior. Only the low inputs on that support enter the seed. -/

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

def region (m N : ℕ) (q : ℝ) : Acceleration.Order.Range Output Input where
  high i j := graph X₀.F u r q (cone m N i j)
  low i j := points (low Q Δ p) (cone m N i j)
  high_mono h _ := Acceleration.Order.graph_mono (cone_mono h)
  low_mono h _ := Acceleration.Order.points_mono (cone_mono h)

theorem located : Located m q Y.operator :=
  Acceleration.Order.locate Y.sites (fun _ => Y.R) q

theorem clipped_start (c : Inputs o) {W W' : Set Site} (hW : W ⊆ W') (hu : W ⊆ ↑U) :
    ∀ᶠ w : ℝ × Input × Input in 𝓝 0, w.2 ∈ points (low Q Δ p) W' →
      (localSeed X₀ z g o hp.one (c,some U) w.1 w.2.1,
        localSeed X₀ z g o hp.one (c,none) w.1 w.2.2) ∈ graph X₀.F u r q W := by
  have hi := Euclidean.initial X₀ z g o hW hp.one c c (fun _ _ _ _ => rfl)
  filter_upwards [hi] with w hw hv X hn hx
  have hs : X ⊆ U := fun x h => hu (hx x h)
  change Bundle.view X₀.F u r (q^2) X (localSeed X₀ z g o hp.one (c,some U) w.1 w.2.1) =
    Bundle.view X₀.F u r (q^2) X (localSeed X₀ z g o hp.one (c,none) w.1 w.2.2)
  rw [view_seed _ _ _ _ _ _ _ _ hs,seed_none]
  exact hw hv X hn hx

theorem origin (c : Inputs o × Option (Finset Site)) :
    localSeed X₀ z g o hp.one c 0 0 = 0 := by
  rw [localSeed,seriesAt_base,map_zero,sub_zero,map_zero,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
