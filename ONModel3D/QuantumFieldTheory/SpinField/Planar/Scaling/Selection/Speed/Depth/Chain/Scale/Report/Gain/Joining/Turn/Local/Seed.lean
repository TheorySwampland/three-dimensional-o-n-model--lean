module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Definition

/-! Use the original linear insertion on all sites and clip only the nonlinear remainder. -/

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

def projection (F : Frame κ) (u r : ℝ) (U : Option (Finset Site)) :
    Activity F u r →L[ℝ] Activity F u r :=
  match U with
  | none => ContinuousLinearMap.id ℝ _
  | some W => clip F u r W

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem projection_norm (U : Option (Finset Site)) :
    ‖projection F u r U‖ ≤ 1 := by
  cases U with
  | none => exact ContinuousLinearMap.norm_id_le
  | some W => exact clip_norm W

def injection : Input →L[ℝ] Output :=
  (ContinuousLinearMap.inl ℝ (Sheet Site E) (Bundle.Sector X₀.F u r)).comp
    (Bundle.repeatAlong id z.Y.J)

def localSeed (hq : 1 ≤ q) (c : Inputs o × Option (Finset Site)) (t : ℝ) (v₀ : Input) :=
  injection X₀ z v₀ + projection X₀.F u r c.2
    (seriesAt X₀ z g o hq c.1 t v₀ - injection X₀ z v₀)

variable (hq : 1 ≤ q) (c : Inputs o) (t : ℝ) {W : Finset Site}

theorem seed_none (v₀ : Sheet Site (low Q Δ p)) :
    localSeed X₀ z g o hq (c,none) t v₀ = seriesAt X₀ z g o hq c t v₀ := by
  change injection X₀ z v₀ + (seriesAt X₀ z g o hq c t v₀ - injection X₀ z v₀) = _
  rw [add_comm,sub_add_cancel]

theorem view_seed (v₀ : Sheet Site (low Q Δ p)) (hx : X ⊆ W) :
    Bundle.view X₀.F u r (q^2) X (localSeed X₀ z g o hq (c,some W) t v₀) =
      Bundle.view X₀.F u r (q^2) X (seriesAt X₀ z g o hq c t v₀) := by
  change Bundle.view X₀.F u r (q^2) X (injection X₀ z v₀ + clip X₀.F u r W
    (seriesAt X₀ z g o hq c t v₀ - injection X₀ z v₀)) = _
  rw [map_add,view_clip,ite_eq_left hx,map_sub,add_comm,sub_add_cancel]

theorem view_outside (v₀ : Sheet Site (low Q Δ p)) (hx : ¬ X ⊆ W) :
    Bundle.view X₀.F u r (q^2) X (localSeed X₀ z g o hq (c,some W) t v₀) =
      Bundle.view X₀.F u r (q^2) X (injection X₀ z v₀) := by
  change Bundle.view X₀.F u r (q^2) X (injection X₀ z v₀ + clip X₀.F u r W
    (seriesAt X₀ z g o hq c t v₀ - injection X₀ z v₀)) = _
  rw [map_add,view_clip,ite_eq_right hx,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
