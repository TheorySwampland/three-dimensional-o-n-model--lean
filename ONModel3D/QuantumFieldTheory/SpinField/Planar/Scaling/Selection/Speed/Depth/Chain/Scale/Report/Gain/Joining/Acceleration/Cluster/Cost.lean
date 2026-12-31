module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Product
import Mathlib.Tactic.Positivity

/-! With the block and the delay fixed, every placement
cost is at most an exponential in the original number of
occupied sites, independent of their arrangement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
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

def factor (F : Frame κ) (η : Wide) (a m : ℕ) := max 1
  (max ((scale F a).val ^ (-Letter.Period.Magnetic.Placement.loss F η.val))
    (((width m:ℝ)⁻¹) ^ (-Letter.Period.Magnetic.Placement.loss F η.val)))

def overhead (F : Frame κ) (η : Wide) (a m : ℕ) := Real.exp η.val * factor F η a m

theorem overhead_one (F : Frame κ) (η : Wide) (a m : ℕ) :
    1 ≤ overhead F η a m :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr η.nonneg) (le_max_left _ _)

theorem zoom_bound (F : Frame κ) (a m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :
    (Register.zoom F a m H D X).val ^ (-Letter.Period.Magnetic.Placement.loss F η.val) ≤
      factor F η a m := by
  rw [Register.zoom]
  split
  · exact (le_max_left _ _).trans (le_max_right _ _)
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem layout_bound (hd : 0 < size D) :
    (layout g h).cost η.val ≤ overhead F η a m ^ size D := by
  rw [Support.Layout.cost,overhead,mul_pow]
  refine mul_le_mul (le_self_pow₀ (Real.one_le_exp_iff.mpr η.nonneg) hd.ne') ?_
    (Finset.prod_nonneg fun i _ => (pow_pos (Real.rpow_pos_of_pos
      ((layout g h).scale i).property _) _).le) (by positivity)
  have he : (∏ i, factor F η a m ^ (site h i).card) = factor F η a m ^ size D := by
    rw [prod_pow_eq_pow_sum,size_eq]
  refine le_trans (prod_le_prod₀ ?_ ?_) he.le
  · exact fun i _ => (pow_pos (Real.rpow_pos_of_pos ((layout g h).scale i).property _) _).le
  intro i _
  rw [source_size]
  exact pow_le_pow_left₀ (Real.rpow_pos_of_pos ((layout g h).scale i).property _).le
    (zoom_bound η F a m H D (site h i)) _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
