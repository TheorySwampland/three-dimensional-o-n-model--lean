module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Decay.Definition
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Absolute convergence of the repaired table

Each axis gives fourth-order decay uniformly in the other coordinate.
Use the stronger of the two bounds at each site to dominate by a
product of two summable quadratic tails.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

variable {f : ℤ → ℝ} {B B' : ℝ} {c : Table}

theorem abs_difference_le (hf : ∀ i, |f i| ≤ B) (i : ℤ) :
    |difference f i| ≤ 16*B := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf (i+2))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hf (i+1))
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hf i)
  obtain ⟨h₇,h₈⟩ := abs_le.mp (hf (i-1))
  obtain ⟨h₉,h₁₀⟩ := abs_le.mp (hf (i-2))
  unfold difference
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem decay_weight {p : ℕ} (hp : 1 < p) :
    Summable (fun i : ℤ => 1 / (1 + |(i:ℝ)|)^p) := by
  have h := (Real.summable_one_div_nat_pow.mpr hp).comp_injective Nat.succ_injective
  apply Summable.of_nat_of_neg
  all_goals
    simpa only [Function.comp_def, Int.cast_neg, abs_neg, Int.cast_natCast,
      fun n : ℕ => abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)), Nat.cast_succ, add_comm] using h

theorem Decay.summable (h : Decay f B) : Summable (difference f) := by
  refine Summable.of_norm_bounded ((decay_weight (p := 4) (by decide)).mul_left B) fun i => ?_
  rw [Real.norm_eq_abs, mul_one_div]
  exact h i

theorem repair_swap (c : Table) (i j : ℤ) :
    repair c i j = difference (fun k => difference (fun s => c s k) i) j := by
  unfold repair difference
  ring

private theorem fourth_to_product {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    {u A M : ℝ} (h : u ≤ 16 * (A / x^4)) (hM : A ≤ M) (h₀ : 0 ≤ M) :
    u ≤ 16 * M * (1 / x^2 * (1 / y^2)) := by
  have hx := hy.trans_le hyx
  have hd : x^2 * y^2 ≤ x^4 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyx 2) (sq_nonneg x)).trans_eq
      (by ring)
  rw [one_div_mul_one_div, mul_assoc 16 M, mul_one_div]
  exact h.trans (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hM (by positivity)).trans
      (div_le_div_of_nonneg_left h₀ (by positivity) hd)) (by norm_num))

theorem two_summable (h : ∀ j, Decay (fun i => c i j) B)
    (k : ∀ i, Decay (c i) B') : Summable (Function.uncurry (repair c)) := by
  let M := max |B| |B'|
  have hM : 0 ≤ M := (abs_nonneg B).trans (le_max_left _ _)
  have hw := decay_weight (p := 2) (by decide)
  refine Summable.of_norm_bounded ((hw.mul_of_nonneg hw (fun _ => by positivity)
    (fun _ => by positivity)).mul_left (16*M)) ?_
  rintro ⟨i,j⟩
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
  rcases le_total (1 + |(j:ℝ)|) (1 + |(i:ℝ)|) with hij | hij
  · rw [repair_swap]
    exact fourth_to_product (by positivity) hij
      (abs_difference_le (fun t => h t i) j) ((le_abs_self B).trans (le_max_left _ _)) hM
  · rw [mul_comm (1 / (1 + |(i:ℝ)|)^2)]
    exact fourth_to_product (by positivity) hij
      (abs_difference_le (fun s => k s j) i) ((le_abs_self B').trans (le_max_right _ _)) hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
