module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Matrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Account for both fixed lists of endpoint coefficients using one constant before any radius, accuracy or time is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Joint.Density (bridgeMatrix)
open Meet.Graph (Entries)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}


def weight (F : Frame κ) : ℝ :=
  1 + (∑ i, ∑ d, |F.ends.left i d|) + ∑ i, ∑ d, |F.ends.right i d|

theorem one (F : Frame κ) : 1 ≤ weight F := by
  unfold weight
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem left (F : Frame κ) (i : κ) : (∑ d, |F.ends.left i d|) ≤ weight F := by
  refine (single_le_sum (f := fun j => ∑ d, |F.ends.left j d|)
    (fun _ _ => by positivity) (mem_univ i)).trans ?_
  unfold weight
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))

theorem right (F : Frame κ) (i : κ) : (∑ d, |F.ends.right i d|) ≤ weight F := by
  refine (single_le_sum (f := fun j => ∑ d, |F.ends.right j d|)
    (fun _ _ => by positivity) (mem_univ i)).trans ?_
  unfold weight
  exact le_add_of_nonneg_left (by positivity)

theorem both (F : Frame κ) (i j : κ) :
    (∑ d : Fin F.ends.count × Fin F.ends.count,
      |F.ends.left i d.1 * F.ends.right j d.2|) ≤ weight F^2 := by
  simp only [Fintype.sum_prod_type,abs_mul,← mul_sum,← sum_mul,sq]
  exact mul_le_mul (left F i) (right F j) (by positivity) (zero_le_one.trans (one F))

theorem weighted {ι : Type} [Fintype ι] {r : ι → ℝ} {x : ι → Direction}
    (hr : (∑ i, |r i|) ≤ R) (hA : 0 ≤ A) (hx : ∀ i, testNorm k 1 (x i) ≤ A) :
    testNorm k 1 (∑ i, r i • x i) ≤ R*A := by
  refine (map_sum_le_sum ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hr hA))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Algebra.smul_def]
  exact (TreeJet.scaled ..).trans (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
