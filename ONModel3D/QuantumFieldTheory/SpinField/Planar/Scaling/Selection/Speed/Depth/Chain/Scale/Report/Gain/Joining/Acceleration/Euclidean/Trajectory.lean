module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Real

/-! The starting tilt is a function of the actual child
words. The positive weight and the background array use the
same vector in every cell. -/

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

open Recovery.Letter (Word)

variable (o : Operations X₀.F r H δ η θ C)
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

def tilt (v : Sheet Site L) (x : Site) (w : Word A m) : ℝ := 1 + z.Y.probe w (v x)

theorem interior (v : Sheet Site L) (x : Site) (w w' : Word A m)
    (he : ∀ j : ↥(box m), j.val ∈ box (m/2) → w j = w' j) :
    tilt X₀ z v x w = tilt X₀ z v x w' := by
  have ht := z.Y.inner w w' (by rw [Nat.sub_sub_self (Nat.div_le_self m 2)]; exact he)
  rw [tilt,tilt,ht]

theorem tilt_bound (v : Sheet Site L) (x : Site) (w : Word A m) :
    |tilt X₀ z v x w - 1| ≤ T*‖v‖ := by
  rw [tilt,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (z.Y.probe w).le_of_opNorm_le_of_le (z.probe w)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero v x)

structure Trajectory (K ρ t : ℝ) (v : Sheet Site L) (Y : ℕ → Activity X₀.F u r) : Prop where
  small : ‖v‖ ≤ K*‖t‖
  bound : ∀ i, ‖Y i‖ ≤ K*‖t‖*ρ^i
  first : Y 0 = (seed X₀ z g o hp.one).series.run t v
  step : ∀ i, Y (i+1) = Cluster.advance X₀ g hp curve t (Y i)
  positive : ∀ x w, 1/2 ≤ tilt X₀ z v x w

theorem Trajectory.support {K ρ t : ℝ} {v : Sheet Site L} {Y : ℕ → Activity X₀.F u r}
    (b : Trajectory X₀ z g o hp curve K ρ t v Y) (i : ℕ) (X : Finset Site) :
    Bundle.weight (q^2) X * ‖Bundle.view X₀.F u r (q^2) X (Y i)‖ ≤ K*‖t‖*ρ^i :=
  (Bundle.view_bound (sq_pos_of_pos (one_pos.trans_le hp.one)) X _).trans (b.bound i)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
