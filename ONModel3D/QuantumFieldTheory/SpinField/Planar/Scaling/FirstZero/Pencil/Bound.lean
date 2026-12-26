module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Bound.Word
import Mathlib.Tactic.FieldSimp

/-! With the three factorials of the generating function included,
the removal multiplicity cancels the extra negative factorial.
Each positive source retains its own first-order bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision

variable {μ : FieldLaw 2} {A : Source} {f : RealTest}

theorem norm_coeff (μ : FieldLaw 2) (A : Source) (f : RealTest) (j k : ℕ) :
    ‖coeff μ A f j k‖ = ‖word μ A f j k‖ /
      ((j.factorial : ℝ) * k.factorial * (j+k).factorial) := by
  simp only [coeff, norm_div, norm_mul, Complex.norm_natCast]

variable {C : ℝ} (hm : RegularLaw μ) (ha : Valid A) (hf : Window f)
include hm ha hf

theorem coeff_eq_norm (j k : ℕ) : coeff μ A f j k = (‖coeff μ A f j k‖ : ℂ) := by
  rw [norm_coeff, coeff, word_table μ ha hf, hm.stable.norm_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact congrArg (· / _) (hm.stable.symmetric.real _ _)

theorem coeff_real (j k : ℕ) : coeff μ A f j k = ((coeff μ A f j k).re : ℂ) := by
  rw [coeff_eq_norm hm ha hf, Complex.ofReal_re]

theorem coeff_nonneg (j k : ℕ) : 0 ≤ (coeff μ A f j k).re := by
  rw [coeff_eq_norm hm ha hf, Complex.ofReal_re]
  exact norm_nonneg _

theorem coeff_bound (ha' : price μ (A 0) (A 1) ≤ C) (hf' : price μ f (A 1) ≤ C) :
    Bound (coeff μ A f) C := by
  intro j k
  rw [norm_coeff]
  refine (div_le_div_of_nonneg_right (word_bound hm ha hf ha' hf' j k) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

theorem coeff_left (j k : ℕ) :
    ((j : ℝ) + 1) * ‖coeff μ A f (j+1) k‖ ≤ price μ (A 0) (A 1) * ‖coeff μ A f j k‖ := by
  have he := word_left hm ha hf j k
  simp only [norm_coeff, Nat.succ_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] at he ⊢
  field_simp
  linarith only [he]

theorem coeff_right (j k : ℕ) :
    ((k : ℝ) + 1) * ‖coeff μ A f j (k+1)‖ ≤ price μ f (A 1) * ‖coeff μ A f j k‖ := by
  have he := word_right hm ha hf j k
  simp only [norm_coeff, ← Nat.add_assoc j k 1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] at he ⊢
  field_simp
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
