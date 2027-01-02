module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical insertion windows on one string shrink geometrically. Their reference sizes and centers are the ones in the original measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart

open Finset Filter Critical
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}

theorem scale_mono (u : Spot) (ht : 4 ≤ t) : Antitone (u.size t) := by
  intro i j hij
  have ht' : 1 ≤ t := by linarith only [ht]
  exact div_le_div_of_nonneg_left u.start.le (pow_pos (zero_lt_one.trans_le ht') _)
    (pow_le_pow_right₀ ht' hij)

theorem inner_scale (ht : 4 ≤ t) (p : I → Spot) (i : Position d) :
    (p i.1).size t (d i.1) ≤ reach p d t i :=
  scale_mono (p i.1) ht (Nat.succ_le_of_lt i.2.isLt)

theorem shrink (u : Spot) (ht : 100 ≤ t) {j k : ℕ} (h : j < k) :
    100 * u.size t k ≤ u.size t j := by
  have ht' : 4 ≤ t := by linarith only [ht]
  refine (mul_le_mul_of_nonneg_right ht (u.size_pos ht' _).le).trans ?_
  exact (mul_le_mul_of_nonneg_left (scale_mono u ht' (Nat.succ_le_of_lt h))
    (zero_le_four.trans ht')).trans_eq (u.next ht' j).symm

def label (p : I → Spot) (d : I → ℕ) (i : Position d) := (p i.1).x

def sizeAt (p : I → Spot) (d : I → ℕ) (ht : 100 ≤ t) (i : Position d) : Spacing :=
  ⟨10*reach p d t i,mul_pos (by norm_num) (reach_pos p (by linarith only [ht]) i)⟩

def band (p : I → Spot) (d : I → ℕ) (t : ℝ) (i : Position d) : Set (Point 2) :=
  {x | radius (x - label p d i) < 10 * reach p d t i ∧
    10 * reach p d t i / 8 ≤ radius (x - label p d i)}

theorem outer_size (ht : 100 ≤ t) (p : I → Spot) (i : Position d) :
    100 * reach p d t i ≤ (p i.1).R := by
  have ht' : 4 ≤ t := by linarith only [ht]
  exact (mul_le_mul_of_nonneg_right ht (reach_pos p ht' i).le).trans (reach_le p ht' i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
