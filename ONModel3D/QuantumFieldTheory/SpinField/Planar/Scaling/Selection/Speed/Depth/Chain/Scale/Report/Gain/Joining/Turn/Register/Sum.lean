module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Obtain the complete operator series and the strict tail bound
for the marked layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

open Filter Finset Acceleration
open scoped Classical Topology
open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Bundle (Pair)
open Acceleration.Register (Packet size anchor constant)
open Acceleration.Cluster (Scheme Paid entry site overhead overhead_one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {s d : ℕ} {q C L ε : ℝ}
    {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

local notation "Input" => ℝ × Pair F u r

open Acceleration.Cluster (weighted_sum)

local instance completeLayer (d : ℕ) (Y : Finset Site) :
    CompleteSpace (Input [×d]→L[ℝ] Space F u r Y) := by
  apply ContinuousMultilinearMap.instCompleteSpace

def coefficient (q : ℝ) (Y : Finset Site) (d : ℕ) : Input [×d]→L[ℝ] Space F u r Y :=
  ∑' s, layer g η q Y d s

theorem converges (hp : Paid F η a m H ε q) (Y : Finset Site) (d : ℕ) :
    Summable (layer g η q Y d) ∧
      Bundle.weight (q^2) Y * ‖coefficient g η q Y d‖ ≤ 2*(q^3)^d :=
  weighted_sum (Bundle.weight_pos (sq_pos_of_pos (one_pos.trans_le hp.one)) Y)
    (layer_bound g η hp Y d)

def tail (q : ℝ) (Y : Finset Site) : Input [×1]→L[ℝ] Space F u r Y :=
  ∑' s, layer g η q Y 1 (s+2)

theorem tail_bound (hp : Paid F η a m H ε q) (Y : Finset Site) :
    Bundle.weight (q^2) Y * ‖tail g η q Y‖ ≤ ε := by
  have hh (s : ℕ) : Bundle.weight (q^2) Y * ‖layer g η q Y 1 (s+2)‖ ≤ ε/2 * (1/2:ℝ)^s :=
    (layer_small g η hp Y (Nat.le_add_left _ _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
        (by norm_num) (by norm_num) (Nat.le_add_right _ _)) (half_pos hp.target).le)
  exact (weighted_sum (Bundle.weight_pos (sq_pos_of_pos (one_pos.trans_le hp.one)) Y)
    hh).2.trans_eq (by ring)

theorem coefficient_one (hp : Paid F η a m H ε q) (Y : Finset Site) :
    coefficient g η q Y 1 = layer g η q Y 1 1 + tail g η q Y := by
  rw [coefficient,← (converges g η hp Y 1).1.sum_add_tsum_nat_add 2,
    Finset.sum_range_succ,Finset.sum_range_one,empty_layer,zero_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
