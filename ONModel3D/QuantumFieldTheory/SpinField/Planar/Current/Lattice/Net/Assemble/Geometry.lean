module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition

/-!
# Cubes with rounded centers

The center of a cube is rounded to a lattice site and the size is rounded up.
For a small spacing the lattice cube contains the given one, the double cube
stays inside the cube of four times the size, and distinct cubes stay apart.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Scaling.Collision (cell)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology RealInnerProductSpace

variable {a : Spacing} {r : ℝ} {c d : Point 2} {x : Site}

/-- The lattice size of a cube of half-size r. -/
def half (r : ℝ) (a : Spacing) : ℕ := ⌈r / a.val⌉₊ + 1

theorem half_low (a : Spacing) (r : ℝ) : r + a.val ≤ a.val * half r a := by
  have ha : 0 < a.val := a.property
  have h := Nat.le_ceil (r / a.val)
  rw [div_le_iff₀ ha] at h
  rw [half, Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_comm a.val]
  linarith only [h]

theorem half_high (a : Spacing) (hr : 0 ≤ r) : a.val * half r a ≤ r + 2 * a.val := by
  have ha : 0 < a.val := a.property
  have h := (Nat.ceil_lt_add_one (div_nonneg hr ha.le)).le
  have h' := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one] at h'
  rw [half, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  linarith only [h']

theorem cell_error (a : Spacing) (c : Point 2) (j : Fin 3) :
    0 ≤ c j - a.val * (cell a c j : ℝ) ∧ c j - a.val * (cell a c j : ℝ) ≤ a.val := by
  have ha : 0 < a.val := a.property
  have h₁ := Int.floor_le (c j / a.val)
  have h₂ := (Int.lt_floor_add_one (c j / a.val)).le
  rw [le_div_iff₀ ha] at h₁
  rw [div_le_iff₀ ha] at h₂
  change 0 ≤ c j - a.val * (⌊c j / a.val⌋ : ℝ) ∧ c j - a.val * (⌊c j / a.val⌋ : ℝ) ≤ a.val
  constructor <;> linarith only [h₁, h₂]

theorem mem_box_real {n : ℕ} : x ∈ box n ↔ ∀ j, |(x j : ℝ)| ≤ n := by
  rw [mem_box_norm, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  simp only [Int.norm_eq_abs]

theorem inside_cube (h : ‖position a x - c‖ ≤ r) : x - cell a c ∈ box (half r a) := by
  have ha : 0 < a.val := a.property
  refine mem_box_real.mpr fun j => ?_
  have h₁ := (norm_le_pi_norm (position a x - c) j).trans h
  rw [Pi.sub_apply, Real.norm_eq_abs] at h₁
  change |a.val * (x j : ℝ) - c j| ≤ r at h₁
  obtain ⟨h₂, h₃⟩ := cell_error a c j
  refine le_of_mul_le_mul_left ((?_ : _ ≤ r + a.val).trans (half_low a r)) ha
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, Pi.sub_apply, Int.cast_sub]
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂, h₃]

theorem outside_cube (hr : 4 * a.val ≤ r) (h : 4 * r < ‖position a x - c‖) :
    x - cell a c ∉ box (2 * half r a - 1) := by
  have ha : 0 < a.val := a.property
  intro hx
  refine absurd h (not_lt.mpr ((pi_norm_le_iff_of_nonneg (by linarith only [hr, ha])).mpr fun j => ?_))
  have h₁ := mem_box_real.mp hx j
  have hc : ((2 * half r a - 1 : ℕ) : ℝ) = 2 * half r a - 1 := by
    rw [Nat.cast_sub (by unfold half; omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hc] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ ha.le
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, Pi.sub_apply, Int.cast_sub] at h₂
  obtain ⟨h₃, h₄⟩ := cell_error a c j
  have h₅ := half_high a (r := r) (by linarith only [hr, ha])
  rw [Pi.sub_apply, Real.norm_eq_abs]
  change |a.val * (x j : ℝ) - c j| ≤ 4 * r
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith only [h₂.1, h₂.2, h₃, h₄, h₅, hr, ha]

theorem cell_apart (hr : 19 * a.val ≤ r) (h : 10 * r ≤ ‖c - d‖) :
    9 * (half r a : ℝ) ≤ dist (cell a c) (cell a d) := by
  have ha : 0 < a.val := a.property
  by_contra hn
  rw [not_le] at hn
  refine absurd h (not_le.mpr ((pi_norm_lt_iff (by linarith only [hr, ha])).mpr fun j => ?_))
  have h₁ := (dist_le_pi_dist (cell a c) (cell a d) j).trans_lt hn
  rw [Int.dist_eq] at h₁
  have h₂ := mul_lt_mul_of_pos_left h₁ ha
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha] at h₂
  obtain ⟨h₃, h₄⟩ := cell_error a c j
  obtain ⟨h₅, h₆⟩ := cell_error a d j
  have h₇ := half_high a (r := r) (by linarith only [hr, ha])
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_lt] at h₂ ⊢
  constructor <;> linarith only [h₂.1, h₂.2, h₃, h₄, h₅, h₆, h₇, hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble
end
