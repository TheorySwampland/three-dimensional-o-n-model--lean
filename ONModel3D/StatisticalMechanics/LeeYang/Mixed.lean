module

public import ONModel3D.StatisticalMechanics.LeeYang.Mark
public import ONModel3D.StatisticalMechanics.LeeYang.Wave

/-! Mixed insertions through the wave step. The marked coordinates
exclude the auxiliary variable, continuity/cone-source.md, lines 105–113. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {I : Type*} {N : ℕ+}

theorem mixed_add (l : List (I × Fin N)) (P Q : MvPolynomial (Axis I N) ℝ) :
    mixed l (P + Q) = mixed l P + mixed l Q := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [mixed, ih, map_add, mixed, mixed]

theorem mixed_sub (l : List (I × Fin N)) (P Q : MvPolynomial (Axis I N) ℝ) :
    mixed l (P - Q) = mixed l P - mixed l Q := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [mixed, ih, map_sub, mixed, mixed]

theorem mixed_zero (l : List (I × Fin N)) : mixed l 0 = 0 := by
  simpa only [sub_self] using mixed_sub l 0 0

theorem mixed_C_mul (l : List (I × Fin N)) (r : ℝ) (P : MvPolynomial (Axis I N) ℝ) :
    mixed l (C r * P) = C r * mixed l P := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [mixed, ih, pderiv_C_mul, mixed]

theorem mixed_sum {α : Type*} (l : List (I × Fin N)) (S : Finset α)
    (f : α → MvPolynomial (Axis I N) ℝ) :
    mixed l (∑ i ∈ S, f i) = ∑ i ∈ S, mixed l (f i) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [mixed, ih, map_sum]

theorem mixed_step (l : List (I × Fin N)) (P : MvPolynomial (Axis I N) ℝ) :
    mixed l (-(X none ^ 2) * P) = -(X none ^ 2) * mixed l P := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [mixed, ih, pderiv_mul, map_neg, pderiv_pow, pderiv_X_of_ne (show none ≠ some p by simp),
      mul_zero, neg_zero, zero_mul, zero_add, mixed]

theorem mixed_pderiv (l : List (I × Fin N)) (i : Axis I N) (P : MvPolynomial (Axis I N) ℝ) :
    mixed l (pderiv i P) = pderiv i (mixed l P) := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [mixed, ih, pderiv_comm, mixed]

theorem mixed_dir [Fintype I] (l : List (I × Fin N)) {v : Axis I N → ℝ} (hv : v none = 0)
    (P : MvPolynomial (Axis I N) ℝ) :
    mixed l (dir v P) = ∑ p : I × Fin N, C (v (some p)) * mixed (p :: l) P := by
  rw [dir, mixed_sum, Fintype.sum_option]
  simp only [mixed_C_mul, mixed_pderiv, hv, map_zero, zero_mul, mixed_zero, zero_add, mixed]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
