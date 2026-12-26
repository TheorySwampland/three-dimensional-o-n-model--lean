module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Box
import Mathlib.Tactic.FieldSimp

/-! Uniform row and near-diagonal estimates. The constant does not
depend on the center or either radius. The mesh threshold may depend
on the two positive radii fixed before taking the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point unit unit_pos)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem row_bound (h : Regular ν z Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop,
      ∀ x : Point 2, ∀ i ∈ cube n x r, avg n x r (link ν z n i) ≤ C * factor Δ r := by
  obtain ⟨C, hC, hbox⟩ := box_bound h
  refine ⟨C * 4 ^ 3, by positivity, ?_⟩
  intro r hr
  have h₄ : 0 < 4 * r := by positivity
  filter_upwards [cube_near hr, hbox _ h₄] with n hnear hn x i hi
  have hd (j : Site) (hj : j ∈ cube n x r) : dist (point n i) (point n j) ≤ 4 * r :=
    (dist_triangle_right _ _ x).trans
      ((add_le_add (hnear x i hi) (hnear x j hj)).trans_eq (by ring))
  have hu := mul_le_mul_of_nonneg_left (sum_link_le h.free z h₄.le hd) (pow_pos (unit_pos n) 3).le
  rw [← mul_assoc] at hu
  refine avg_le_of_scaled_sum hr (mul_nonneg (by positivity) (factor_pos Δ hr).le) ?_
  have hf := factor_antitone (show 0 < Δ by linarith only [h.lower]) hr
    (show r ≤ 4 * r by linarith only [hr])
  exact (hu.trans hn).trans ((mul_le_mul_of_nonneg_left hf
    (mul_nonneg hC.le (pow_pos h₄ 3).le)).trans_eq (by ring))

theorem near_row_bound (h : Regular ν z Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ (x : Point 2) (i : Site),
        avg n x r (fun j => if dist (point n i) (point n j) ≤ δ then link ν z n i j + 1 else 0) ≤
          C * (δ ^ 3 / r ^ 3) * (factor Δ δ + 1) := by
  obtain ⟨C, hC, hbox⟩ := box_bound h
  refine ⟨max C 27, hC.trans_le (le_max_left _ _), ?_⟩
  intro r hr δ hδ
  have hf := factor_pos Δ hδ
  filter_upwards [hbox _ hδ, cube_card_upper hδ] with n hn hc x i
  let U := (cube n x r).filter (fun j => dist (point n i) (point n j) ≤ δ)
  have hd (j : Site) (hj : j ∈ U) : dist (point n i) (point n j) ≤ δ :=
    (Finset.mem_filter.mp hj).2
  have hunit := (pow_pos (unit_pos n) 3).le
  have hu := mul_le_mul_of_nonneg_left (sum_link_le h.free z hδ.le hd) hunit
  rw [← mul_assoc] at hu
  have hcard : unit n ^ 3 * U.card ≤ 27 * δ ^ 3 := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_near_le hδ.le hd)) hunit).trans ?_
    rw [← cube_card_box n x δ]
    exact hc x
  refine avg_le_of_scaled_sum hr (by positivity) ?_
  rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add]
  refine (add_le_add (hu.trans hn) hcard).trans ?_
  have hm : C * factor Δ δ + 27 ≤ max C 27 * (factor Δ δ + 1) := by
    rw [mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.le) (le_max_right _ _)
  calc
    _ = δ ^ 3 * (C * factor Δ δ + 27) := by ring
    _ ≤ δ ^ 3 * (max C 27 * (factor Δ δ + 1)) :=
      mul_le_mul_of_nonneg_left hm (pow_pos hδ _).le
    _ = _ := by field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
