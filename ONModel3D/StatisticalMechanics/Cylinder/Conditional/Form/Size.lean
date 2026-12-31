module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Load
import Mathlib.Tactic

/-! The first two explicit rotations of a form. A diagonal term pays
for differentiating the local spin and the coefficient edge pays
for differentiating the weighted sum at the other site. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

omit [AddCommGroup T] [DecidableEq T] in
theorem Regular.entry (hd : Regular d w) (i j : T) : |d i j| ≤ 1 :=
  (single_le_sum (fun x _ => abs_nonneg (d i x)) (mem_univ j)).trans (hd.row i)

omit [AddCommGroup T] [DecidableEq T] in
theorem Regular.weighted (hd : Regular d w) (i : T) {x : T → ℝ} (hx : ∀ j, |x j| ≤ 1) :
    |∑ j, 2 * d i j * x j| ≤ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun j => 2 * |d i j|) fun j _ => ?_).trans ?_
  · rw [abs_mul,abs_mul,abs_two]
    exact mul_le_of_le_one_right (by positivity) (hx j)
  rw [← mul_sum]
  exact mul_le_of_le_one_right zero_le_two (hd.row i)

omit [AddCommGroup T] [DecidableEq T] in
theorem along_le (hd : Regular d w) (c : Fin N) (i : T) (σ : T → Spin N) :
    |along d c i σ| ≤ 2 :=
  hd.weighted i (fun j => spin_le (σ j) c)

omit [AddCommGroup T] [DecidableEq T] in
theorem total_le (hd : Regular d w) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    |total d w i σ ε| ≤ 3 :=
  (abs_add_le ..).trans ((add_le_add (hd.weighted i (fun j => val_le j σ ε))
    (hd.linear i)).trans_eq (by norm_num))

omit [AddCommGroup T] [DecidableEq T] in
theorem rest_le (hd : Regular d w) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    |rest d w i σ ε| ≤ 5 := by
  refine (abs_sub ..).trans ((add_le_add (total_le hd i σ ε) ?_).trans_eq (by norm_num :
    (3:ℝ) + 2 = 5))
  rw [abs_mul,abs_mul,abs_two]
  exact (mul_le_of_le_one_right (by positivity) (val_le i σ ε)).trans
    (mul_le_of_le_one_right zero_le_two (hd.entry i i))

omit [AddCommGroup T] [DecidableEq T] in
theorem cross_le (hd : Regular d w) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    |cross d w i σ ε| ≤ 5 := by
  rw [cross,abs_mul,bit_abs,one_mul]
  exact rest_le hd i σ ε

omit [AddCommGroup T] [DecidableEq T] in
theorem drift_le (hd : Regular d w) (c : Fin N) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    |drift d w c i σ ε| ≤ 5 := by
  refine (abs_sub ..).trans ((add_le_add ?_ ?_).trans_eq (by norm_num : (2:ℝ)+3 = 5))
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (spin_le (σ i) 0)).trans (along_le hd c i σ)
  rw [abs_mul,abs_mul,bit_abs,one_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (spin_le (σ i) c)).trans (total_le hd i σ ε)

omit [AddCommGroup T] in
theorem dDrift_le (hd : Regular d w) (c : Fin N) (i j : T)
    (σ : T → Spin N) (ε : T → ℤˣ) :
    |dDrift d w c i j σ ε| ≤ 5 * diag i j + 4 * |d j i| := by
  have hvj : |axis σ j| ≤ 1 := spin_le (σ j) 0
  have hvi : |axis σ i| ≤ 1 := spin_le (σ i) 0
  have hl := diag_le i j
  refine (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_))
    ((abs_add_le ..).trans (add_le_add ?_ ?_))).trans_eq (by ring :
      diag i j * 2 + 2 * |d j i| + (diag i j * 3 + 2 * |d j i|) =
        5 * diag i j + 4 * |d j i|))
  · rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg hl]
    exact mul_le_mul (mul_le_of_le_one_right hl (spin_le _ _)) (along_le hd c j σ) (abs_nonneg _) hl
  · rw [abs_mul,abs_mul,abs_mul,abs_two]
    exact (mul_le_of_le_one_left (by positivity) hvj).trans
      (mul_le_of_le_one_right (by positivity) hvi)
  · rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_mul,bit_abs,one_mul]
    exact mul_le_mul (mul_le_of_le_one_right hl hvj) (total_le hd j σ ε) (abs_nonneg _) hl
  rw [abs_mul,abs_mul,bit_abs,one_mul,abs_neg,abs_mul,abs_mul,abs_two,abs_mul,bit_abs,one_mul]
  exact (mul_le_of_le_one_left (by positivity) (spin_le (σ j) c)).trans
    (mul_le_of_le_one_right (by positivity) (spin_le (σ i) c))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
