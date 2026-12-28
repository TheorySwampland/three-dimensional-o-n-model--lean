module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summation of an inverse power against a lattice weight with polynomial ball masses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open StatisticalMechanics Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {x y : Site} {r t m : ℕ} {p A : ℝ} {V : Finset Site}

variable {w : Site → ℝ}

theorem inner_sum (hp : 0 ≤ p) (hm : p < (m:ℝ)) (hA : 0 ≤ A) (hw : ∀ y, 0 ≤ w y)
    (hvol : ∀ u : ℕ, 1 ≤ u → u ≤ r → ∑ y ∈ near x u V, w y ≤ A*(u:ℝ)^m)
    (ht : 1 ≤ t) (hr : t ≤ r) :
    ∑ y ∈ near x t V, w y * proximity t x y ^ p ≤ factor m p * A * (t:ℝ)^m := by
  have hf := factor_one hp hm
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases he : t = 1
    · subst t
      have eq (y) : proximity 1 x y = 1 := proximity_small (by rw [Nat.cast_one]; exact le_max_left ..)
      simp only [eq,Real.one_rpow,mul_one]
      exact (hvol 1 le_rfl hr).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hA hf) (by positivity))
    let u := t/2
    have hu : 1 ≤ u := by unfold u; omega
    have hu' : u < t := by unfold u; omega
    have hs := near_mono hu'.le x V
    have hi := ih u hu' hu (hu'.le.trans hr)
    have hext : ∑ y ∈ near x t V \ near x u V, w y * proximity t x y ^ p ≤
        2^p * (A * (t:ℝ)^m) := by
      calc
        _ ≤ ∑ y ∈ near x t V \ near x u V, 2^p * w y := by
          refine sum_le_sum fun y hy => ?_
          rw [mul_comm (w y)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (proximity_pos ..).le (outer_proximity hy) hp) (hw y)
        _ ≤ _ := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left
            (le_trans ?_ (hvol t ht hr)) (by positivity)
          exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun y _ _ => hw y
    have hint : ∑ y ∈ near x u V, w y * proximity t x y ^ p ≤
        factor m p * (1/2 : ℝ)^((m:ℝ)-p) * (A * (t:ℝ)^m) := by
      calc
        _ ≤ ∑ y ∈ near x u V, ((t:ℝ)/u)^p * (w y * proximity u x y ^ p) := by
          refine sum_le_sum fun y _ => ?_
          have he := Real.rpow_le_rpow (proximity_pos ..).le (compare_proximity hu hu'.le x y) hp
          rw [Real.mul_rpow (by positivity) (proximity_pos ..).le] at he
          exact (mul_le_mul_of_nonneg_left he (hw y)).trans_eq (by ring)
        _ ≤ ((t:ℝ)/u)^p * (factor m p * A * (u:ℝ)^m) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hi (by positivity)
        _ = factor m p * A * (((t:ℝ)/u)^p * (u:ℝ)^m) := by ring
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left (shrink hm hu (t := t) ?_)
            (mul_nonneg (zero_le_one.trans hf) hA)).trans_eq (by ring)
          unfold u
          omega
    rw [← sum_sdiff hs]
    exact (add_le_add hext hint).trans_eq (by rw [← add_mul,add_comm (2^p),factor_step hm]; ring)

/-- A bound on the mass of every concentric ball controls the entire row,
including the diagonal and the portion outside the largest ball. -/
theorem row_sum (hp : 0 ≤ p) (hm : p < (m:ℝ)) (hA : 0 ≤ A) (hw : ∀ y, 0 ≤ w y)
    (hvol : ∀ u : ℕ, 1 ≤ u → u ≤ r → ∑ y ∈ near x u V, w y ≤ A*(u:ℝ)^m)
    (hr : 1 ≤ r) :
    ∑ y ∈ V, w y * proximity r x y ^ p ≤ (∑ y ∈ V, w y) + factor m p * A * (r:ℝ)^m := by
  have hs : near x r V ⊆ V := filter_subset ..
  conv_lhs => rw [← sum_sdiff hs]
  refine add_le_add ?_ (inner_sum hp hm hA hw hvol hr le_rfl)
  refine (sum_le_sum fun y hy => ?_).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset fun y _ _ => hw y)
  obtain ⟨hy,h'⟩ := mem_sdiff.mp hy
  have hd : (r:ℝ) < dist x y := lt_of_not_ge fun h => h' (mem_filter.mpr ⟨hy,h⟩)
  rw [proximity_small (hd.le.trans (le_max_right ..)),Real.one_rpow,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
