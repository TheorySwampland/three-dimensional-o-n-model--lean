module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Linear
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At fixed degree, sum over arbitrary original support
sizes in operator norm. Repeat the estimate after excluding
the contribution of one singleton. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

open Register (fiber mem_fiber constant)
local notation "Input" => ℝ × Pair F u r

local instance completeCoefficients (d : ℕ) (Y : Finset Site) :
    CompleteSpace (Input [×d]→L[ℝ] Space F u r Y) := by
  apply ContinuousMultilinearMap.instCompleteSpace

theorem weighted_sum {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {w K : ℝ} (hw : 0 < w) {f : ℕ → G} (hf : ∀ s, w * ‖f s‖ ≤ K * (1/2:ℝ)^s) :
    Summable f ∧ w * ‖∑' s, f s‖ ≤ 2*K := by
  have h : Summable (fun s : ℕ => K * (1/2:ℝ)^s) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left K
  have ha : Summable (fun i => ‖f i‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun i => (le_inv_mul_iff₀ hw).mpr (hf i)) (h.mul_left w⁻¹)
  refine ⟨ha.of_norm,(mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ha) hw.le).trans ?_⟩
  rw [← tsum_mul_left]
  refine ((ha.mul_left w).tsum_le_tsum hf h).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  ring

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


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
