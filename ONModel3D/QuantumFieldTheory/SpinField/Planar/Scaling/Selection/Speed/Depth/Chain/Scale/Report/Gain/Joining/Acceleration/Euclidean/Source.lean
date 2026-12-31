module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Occupied
import Mathlib.Tactic.Linarith

/-! Install the actual microscopic menu on every cell
with its own source parameter. Only the norm bound is used
when choosing the cost of the reverse insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter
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
open Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)

structure Operations (F : Frame κ) (r H δ : ℝ) (η θ : Wide) (C : ℝ) where
  bound : ℝ
  one : 1 ≤ bound
  column : C ≤ bound
  size : 2*Real.exp θ.val ≤ bound
  room : η.val < θ.val
  insertion : ∀ X, Connected H X → Start.Insertion F (r*(1/2+δ)) r X η θ bound

def source : Start.Source X₀.F (r*(1/2+δ)) r θ (Sheet Site L) where
  pos := g.geometry.step
  lower := by linarith only [mul_pos g.geometry.step g.geometry.slack]
  small := by linarith only [z.size.small]
  protect := g.protect
  column x := z.source.comp (Bundle.get (fun _ => low Q Δ p) x)

theorem source_bound (o : Operations X₀.F r H δ η θ C) (x : Site) :
    ‖(source X₀ z g).column x‖ ≤ o.bound :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg z.source)
      (Bundle.get_norm (F := fun _ : Site => low Q Δ p) x)).trans (z.bound.trans o.column))

variable (o : Operations X₀.F r H δ η θ C)

def beginData : Bundle.StartData X₀.F u r (Sheet Site L) (Bundle.rate o.bound η θ) :=
  Bundle.source (source X₀ z g) g.room (Connected H)
    (Register.singleton_connected g.geometry.positive.le) (fun _ h => h.1)
    o.insertion (source_bound X₀ z g o) o.size

def seed (hq : 1 ≤ q) :=
  (beginData X₀ z g o).expansion (one_le_pow₀ hq : 1 ≤ q^2)
    (Bundle.rate_pos o.one o.room)

theorem first (hq : 1 ≤ q) (v : Sheet Site L) :
    (seed X₀ z g o hq).series.terms 1 (fun _ => (0,v)) =
      (Bundle.repeatAlong id z.Y.J v,0) := by
  refine Bundle.inserted (source X₀ z g) g.room
    (Register.singleton_connected g.geometry.positive.le) (fun _ h => h.1)
    o.insertion (source_bound X₀ z g o) o.size (one_le_pow₀ hq) (Bundle.rate_pos o.one o.room)
    hw ?_ v
  intro x y
  exact (z.price (y x)).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
