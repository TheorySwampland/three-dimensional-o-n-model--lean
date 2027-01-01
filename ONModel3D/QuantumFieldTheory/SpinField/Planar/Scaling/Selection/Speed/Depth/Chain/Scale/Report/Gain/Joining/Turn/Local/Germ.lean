module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Multi

/-! The projected nonlinear remainder is still quadratic at zero, with exactly the original linear part. -/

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

theorem local_cover (hq : 1 ≤ q) (cv : Scalar.Cover (seriesAt X₀ z g o hq)) :
    Nonempty (Scalar.Cover (localSeed X₀ z g o hq)) :=
  projected_cover cv (injection X₀ z) (projection X₀.F u r) projection_norm

theorem local_base (hq : 1 ≤ q) (c : Inputs o × Option (Finset Site)) :
    localSeed X₀ z g o hq c 0 0 = 0 := by
  rw [localSeed,map_zero,Euclidean.seriesAt_base,sub_zero,map_zero,zero_add]

theorem local_derivative (hq : 1 ≤ q) (cv : Scalar.Cover (localSeed X₀ z g o hq))
    (c : Inputs o × Option (Finset Site)) (v₀ : Input) :
    fderiv ℝ (Function.uncurry (localSeed X₀ z g o hq c)) 0 (0,v₀) = injection X₀ z v₀ := by
  let u₀ := seed X₀ z g (o.path c.1 0) hq
  obtain ⟨K,hK⟩ := u₀.series.error (J := injection X₀ z)
    (Euclidean.first X₀ z g (o.path c.1 0) hq)
  refine Menu.partial_eq (f := localSeed X₀ z g o hq c) (G := injection X₀ z) (C := K)
    (cv.component c).hasStrictFDerivAt (local_base X₀ z g o hq c) ?_ v₀
  filter_upwards [hK] with v hv
  rw [localSeed,add_sub_cancel_left]
  exact ((projection X₀.F u r c.2).le_of_opNorm_le (projection_norm _) _).trans
    (by rw [one_mul]; exact hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
