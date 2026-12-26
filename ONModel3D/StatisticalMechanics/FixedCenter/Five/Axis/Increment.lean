module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Rotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity

/-! The fourth-power increment is linear in the scalar product up to a uniform
quadratic remainder. Young's inequality will only be used after the scalar
product is replaced by its conditional mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open Real

theorem abs_diff_le {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a-b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem sin_cos_bound {h : ℝ} (hh : 0 ≤ h) : |cos h * sin h| ≤ h := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one h)).trans
    (abs_sin_le_abs.trans_eq (abs_of_nonneg hh))

theorem sin_sq_bound {h : ℝ} (hh : 0 ≤ h) : sin h ^ 2 ≤ h := by
  rw [← sq_abs, sq]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one h)).trans
    (abs_sin_le_abs.trans_eq (abs_of_nonneg hh))

theorem shift_bound {h v z : ℝ} (hh : 0 ≤ h) (hv : |v| ≤ 1) (hz : |z| ≤ 1) :
    |sin h ^ 2 * v + 2 * cos h * sin h * z| ≤ 3 * h := by
  have h1 : |sin h ^ 2 * v| ≤ h := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) hv).trans (sin_sq_bound hh)
  have h2 : |2 * cos h * sin h * z| ≤ 2 * h := by
    rw [mul_assoc 2, abs_mul, abs_mul 2, abs_of_pos two_pos]
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      (mul_le_mul_of_nonneg_left (sin_cos_bound hh) zero_le_two)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem fourth_shift {a w : ℝ} (ha : |a| ≤ 1) (hw : |w| ≤ 1) :
    (a + w) ^ 4 ≤ a ^ 4 + 4 * a ^ 3 * w + 11 * w ^ 2 := by
  have h1 : a ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ha
  have h2 : w ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hw
  have h3 : a * w ≤ 1 := (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans ha)
  have hc : 6 * a ^ 2 + 4 * a * w + w ^ 2 ≤ 11 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg w)]

theorem fourth_linear {a v z h w : ℝ} (hh : 0 ≤ h) (ha : |a| ≤ 1)
    (hv : |v| ≤ 1) (hz : |z| ≤ 1) (hw : |w| ≤ 1)
    (he : w = sin h ^ 2 * v + 2 * cos h * sin h * z) :
    (a+w)^4 ≤ a^4 + (8 * a^3 * cos h * sin h) * z + 128 * h^2 := by
  have h1 : w ^ 2 ≤ (3 * h) ^ 2 := by
    rw [he, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (shift_bound hh hv hz) 2
  have h2 : sin h ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs, ← sq_abs h]
    exact pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs 2
  have h3 : a ^ 3 * v ≤ 1 := (le_abs_self _).trans (by
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (by positivity) hv).trans (pow_le_one₀ (abs_nonneg _) ha))
  have h4 := (mul_le_of_le_one_right (sq_nonneg (sin h)) h3).trans h2
  refine (fourth_shift ha hw).trans ?_
  rw [he] at h1 ⊢
  linarith only [h1, h4, sq_nonneg h]

theorem young_fourth (a p : ℝ) : 8 * |a| ^ 3 * |p| ≤ a ^ 4 + 432 * p ^ 4 := by
  have h : 0 ≤ (|a| - 6 * |p|) ^ 2 * ((|a| + 2 * |p|) ^ 2 + 8 * |p| ^ 2) := by positivity
  have h1 : |a| ^ 4 = a ^ 4 := Even.pow_abs (by decide : Even 4) _
  have h2 : |p| ^ 4 = p ^ 4 := Even.pow_abs (by decide : Even 4) _
  linarith only [h, h1, h2]

theorem linear_le_fourth {h : ℝ} (hh : 0 ≤ h) (a p : ℝ) :
    (8 * a ^ 3 * cos h * sin h) * p ≤ h * (a ^ 4 + 432 * p ^ 4) := by
  calc
    _ ≤ |(8 * a ^ 3 * cos h * sin h) * p| := le_abs_self _
    _ = |cos h * sin h| * (8 * |a| ^ 3 * |p|) := by
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      ring
    _ ≤ _ := mul_le_mul (sin_cos_bound hh) (young_fourth _ _) (by positivity) hh

variable {V : Type} {d : V → ℝ}

theorem left_unit (hd : d ∈ Set.Icc 0 1) (η : V → Spin 4) (i : V) :
    left d η i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(left_mem hd.1 η).1 i, ((left_mem hd.1 η).2 i).trans (hd.2 i)⟩

theorem right_unit (hd : d ∈ Set.Icc 0 1) (η : V → Spin 4) (i : V) :
    right d η i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [right_eq_sub]
  exact ⟨sub_nonneg.mpr ((left_mem hd.1 η).2 i),
    (sub_le_self _ ((left_mem hd.1 η).1 i)).trans (hd.2 i)⟩

theorem left_increment (hd : d ∈ Set.Icc 0 1) (η : V → Spin 4) (i : V)
    {a h : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hh : 0 ≤ h) :
    (a - left d (swing h η) i)^4 ≤ (a - left d η i)^4 +
      (8 * (a - left d η i)^3 * cos h * sin h) * cross d η i + 128 * h^2 := by
  have hx := left_unit hd η i
  rw [show a - left d (swing h η) i =
    a - left d η i + (left d η i - left d (swing h η) i) by ring]
  refine fourth_linear hh (abs_diff_le ha hx) (abs_diff_le hx (right_unit hd η i))
    (abs_cross_le hd η i) (abs_diff_le hx (left_unit hd _ i)) ?_
  rw [left_swing]
  linear_combination -left d η i * sin_sq_add_cos_sq h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
