module

public import ONModel3D.StatisticalMechanics.Directional.Letter
public import ONModel3D.StatisticalMechanics.Directional.Diameter
public import ONModel3D.StatisticalMechanics.Directional.Surcharge
public import ONModel3D.StatisticalMechanics.Directional.Edge
public import ONModel3D.StatisticalMechanics.Directional.Tanh
import NonGaussianQFT.Deletion.DSSInfluence
import Mathlib.Tactic.Linarith

/-! The coefficient controlling a single change of neighbor in the conditional
spin law. Both endpoint labels are read without using the noise flags.
See ising-ii/random.md, lines 75–91 and 101–106. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {δ β ε : ℝ}

namespace Cover

variable (C : Cover N δ)

def width (β : ℝ) (z w : C.Letter) :=
  β * (height (dir z.1) z.2.val * height (dir w.1) w.2.val *
    |⟪(dir z.1).val,(dir w.1).val⟫_ℝ| + 8 * Real.sqrt δ)

def bond (β ε : ℝ) (z w : C.Letter) :=
  Real.tanh (C.width β z w) + 3*Real.sqrt (C.alpha β ε)

def bound (β ε : ℝ) :=
  kappa N β + (12 * β * Real.sqrt δ + 3 * Real.sqrt (C.alpha β ε)) + Real.sqrt (2*ε)

theorem width_nonneg (hb : 0 ≤ β) (z w : C.Letter) : 0 ≤ C.width β z w := by
  unfold width height
  positivity

theorem bond_nonneg (hb : 0 ≤ β) (ε : ℝ) (z w : C.Letter) : 0 ≤ C.bond β ε z w :=
  add_nonneg (ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.tanh_nonneg_of_nonneg
    (C.width_nonneg hb z w)) (by positivity)

theorem bond_symm (β ε : ℝ) (z w : C.Letter) : C.bond β ε z w = C.bond β ε w z := by
  unfold bond width
  rw [real_inner_comm, mul_comm (height _ _) (height _ _)]

theorem bound_nonneg (hb : 0 ≤ β) (ε : ℝ) : 0 ≤ C.bound β ε :=
  add_nonneg (add_nonneg (kappa_nonneg N hb) (by positivity)) (Real.sqrt_nonneg _)

theorem width_le (hb : 0 ≤ β) {z w : C.Letter} {x y : Spin N}
    (hx : x ∈ C.good z) (hy : y ∈ C.good w) :
    C.width β z w ≤ edge β x y z.1 w.1 + 12 * β * Real.sqrt δ :=
  surcharge hb (C.near_good hx) (C.near_good hy)

theorem interaction_le (hb : 0 ≤ β) (hd : 0 < δ) (hd1 : δ ≤ 1)
    {z w : C.Letter} {x x' y y' : Spin N}
    (hx : x ∈ C.good z) (hx' : x' ∈ C.good z) (hy : y ∈ C.good w) (hy' : y' ∈ C.good w) :
    |β * ⟪x.val-x'.val,y.val-y'.val⟫_ℝ| ≤ 4 * C.width β z w := by
  have h := mul_le_mul_of_nonneg_left (diameter_le hd hd1 (C.near_good hx)
    (C.near_good hx') (C.near_good hy) (C.near_good hy')) hb
  rwa [abs_mul,abs_of_nonneg hb,← div_le_iff₀' (by norm_num : (0:ℝ) < 4),
    mul_div_assoc]

open scoped Classical in
theorem bond_le (hb : 0 ≤ β) (ε : ℝ) (x y : Spin N) (z w : C.Letter) :
    C.bond β ε z w ≤ edge β x y z.1 w.1 +
      (12 * β * Real.sqrt δ + 3 * Real.sqrt (C.alpha β ε)) +
        (if x ∈ C.good z ∧ y ∈ C.good w then 0 else 1) := by
  unfold bond
  split
  · rename_i h
    linarith only [(tanh_le_self (C.width_nonneg hb z w)).trans (C.width_le hb h.1 h.2)]
  · have h : 0 ≤ 12 * β * Real.sqrt δ := by positivity
    linarith only [Real.tanh_lt_one (C.width β z w),edge_nonneg hb x y z.1 w.1,h]

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
