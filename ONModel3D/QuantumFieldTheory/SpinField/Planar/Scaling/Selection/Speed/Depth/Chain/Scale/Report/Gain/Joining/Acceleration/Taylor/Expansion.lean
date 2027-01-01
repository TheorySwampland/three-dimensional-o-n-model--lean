module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Schedule
import Mathlib.Tactic.Positivity

/-! The assembled series obey the same support weight for
every coefficient of the moving expansion. -/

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

variable (o : Program X₀.F r H δ η θ C)
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r

open Taylor (evaluate)
variable (hq : 1 ≤ q)

namespace Schedule

variable (s₀ : Schedule o)

local notation "R" => Taylor.price o.base.bound η θ


theorem bound (i : Inputs o) (k n : ℕ) (X : Finset Site) :
    ‖terms X₀ z g o s₀ i k X n‖ ≤ R^n := by
  have hs := Taylor.price_pos o.base.one o.base.room
  rw [terms]
  split
  · rename_i h
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_of_le_one_left (ContinuousMultilinearMap.opNorm_nonneg _) (Bundle.extend_norm g.room)).trans
        (Taylor.pieces_bound _ _ h.1 (source_bound X₀ z g o.base) o.base.size k n))
  rw [ContinuousMultilinearMap.opNorm_zero]
  positivity

include hq in
theorem weighted (i : Inputs o) (k n : ℕ) (X : Finset Site) :
    Bundle.weight (q^2) X * ‖terms X₀ z g o s₀ i k X n‖ ≤ (q^2*R)^n := by
  have hr := Taylor.price_pos o.base.one o.base.room
  by_cases hn : n < X.card
  · rw [order X₀ z g o s₀ i k X n hn,ContinuousMultilinearMap.opNorm_zero,mul_zero]
    positivity
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ hq : 1 ≤ q^2)
    (by omega : X.card-1 ≤ n)) (bound X₀ z g o s₀ i k n X) (ContinuousMultilinearMap.opNorm_nonneg _) (by positivity)

include hq in
def expansion (k : ℕ) (i : Inputs o) : Bundle.Expansion X₀.F u r (q^2) Input where
  rate := q^2*R
  positive := sq_pos_of_pos (one_pos.trans_le hq)
  scale := mul_pos (sq_pos_of_pos (one_pos.trans_le hq))
    (Taylor.price_pos o.base.one o.base.room)
  terms := terms X₀ z g o s₀ i k
  bound := weighted X₀ z g o hq s₀ i k
  zero := zero X₀ z g o s₀ i k

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
