module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Height
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Square
import Mathlib.Tactic

/-! Bounds for the spatial and temporal components in the scaled Fourier variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
open Real

theorem wave_nonneg (r : ℕ) (k : Frequency) : 0 ≤ wave r k := by
  unfold wave
  positivity

theorem wave_time (hr : 0 < r) (k : Frequency) :
    |(k.1:ℝ)| ≤ r * √(wave r k) := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hw : (2 * π * k.1 / r)^2 ≤ wave r k :=
    le_add_of_nonneg_right (by positivity)
  have hx := Real.sqrt_le_sqrt hw
  rw [Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos
    (by positivity : 0 < 2 * π), abs_of_pos hp] at hx
  exact (le_mul_of_one_le_left (abs_nonneg _)
    (show 1 ≤ 2 * π by linarith only [Real.pi_gt_three])).trans ((div_le_iff₀' hp).mp hx)

theorem wave_space (r : ℕ) (k : Frequency) (i : Fin 2) :
    |(k.2 i:ℝ)| ≤ √(wave r k) := by
  have hh := Finset.single_le_sum (f := fun l => (k.2 l:ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hp : 1 ≤ (2 * π)^2 := one_le_pow₀ (by linarith only [Real.pi_gt_three])
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hh.trans ((le_mul_of_one_le_left
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp).trans
      (le_add_of_nonneg_left (sq_nonneg _))))

theorem propagator_pos (r : ℕ) (ht : 0 < t) (k : Frequency) : 0 < propagator r t k :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (wave_nonneg _ _) ht)

theorem propagator_le (hr : 0 < r) {b : ℝ} (hb : 1 ≤ b) (ht : 0 < t)
    (hbt : 1 ≤ b * t) (k : Frequency) :
    propagator r t k ≤ ((r:ℝ)^2 * b) / height k ^ 2 := by
  have hm : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hw := wave_nonneg r k
  have hh : 1 ≤ b * (wave r k + t) :=
    hbt.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw) (zero_le_one.trans hb))
  have hg := le_mul_of_one_le_left (Real.sqrt_nonneg (b * (wave r k + t))) hm
  have hn : √(wave r k) ≤ √(b * (wave r k + t)) :=
    Real.sqrt_le_sqrt ((le_add_of_nonneg_right ht.le).trans
      (le_mul_of_one_le_left (add_nonneg hw ht.le) hb))
  have he : height k ≤ r * √(b * (wave r k + t)) :=
    max_le ((Real.one_le_sqrt.mpr hh).trans hg)
      (max_le ((wave_time hr k).trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)))
        (max_le ((wave_space r k 0).trans (hn.trans hg)) ((wave_space r k 1).trans (hn.trans hg))))
  have hu := pow_le_pow_left₀ (height_pos k).le he 2
  rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hh), ← mul_assoc] at hu
  rw [propagator, div_le_div_iff₀ (add_pos_of_nonneg_of_pos hw ht) (pow_pos (height_pos k) _), one_mul]
  exact hu

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
