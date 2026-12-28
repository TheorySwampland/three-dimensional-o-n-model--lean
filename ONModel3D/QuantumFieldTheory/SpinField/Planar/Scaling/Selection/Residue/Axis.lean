module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Weight
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.Ring

/-! Shrinking one coordinate in a principalization chart. The factored
monomial still supplies a factor of t for every active coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Finsupp

variable {ι : Type*} [Fintype ι] {y : ι → ℝ} {α β : ι →₀ ℕ} {r t : ℝ} {q : ℕ}

theorem mono_add (α β : ι →₀ ℕ) (y : ι → ℝ) :
    mono (α + β) y = mono α y * mono β y := by
  simp only [mono, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem abs_mono_le (β : ι →₀ ℕ) (y : ι → ℝ) : |mono β y| ≤ ‖y‖ ^ β.degree := by
  rw [mono, ← Real.norm_eq_abs, norm_prod, degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y j) _

/-- The extra q factors in total degree give an ordinary small power
of the chart radius, independently of the relative coordinate sizes. -/
theorem mono_bound (hy : ‖y‖ ≤ r) (h : α ≤ β) (hd : α.degree + q ≤ β.degree) :
    |mono β y| * r ^ (α.degree + q) ≤ |mono α y| * ‖y‖ ^ q * r ^ β.degree := by
  obtain ⟨δ, rfl⟩ := le_iff_exists_add.mp h
  rw [map_add] at hd ⊢
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left hd)
  have hr := (norm_nonneg _).trans hy
  have hδ : |mono δ y| ≤ ‖y‖ ^ q * r ^ n := by
    apply (abs_mono_le δ y).trans
    rw [hn, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _)
      (pow_nonneg (norm_nonneg _) _)
  rw [mono_add, abs_mul, hn]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (abs_nonneg _))
    (pow_nonneg hr (α.degree + q))).trans_eq ?_
  simp only [pow_add]
  ring

variable [DecidableEq ι] {i : ι}

def axis (y : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ := Function.update y i (t * y i)

def direction (y : ι → ℝ) (i : ι) : ι → ℝ := Pi.single i (y i)

omit [Fintype ι] in
@[simp] theorem axis_one (y : ι → ℝ) (i : ι) : axis y i 1 = y := by simp [axis]

@[simp] theorem norm_direction (y : ι → ℝ) (i : ι) : ‖direction y i‖ = |y i| := by
  rw [direction, Pi.norm_single, Real.norm_eq_abs]

omit [Fintype ι] in
theorem axis_direction (y : ι → ℝ) (i : ι) (t : ℝ) :
    direction (axis y i t) i = t • direction y i := by
  simp only [direction, axis, Function.update_self, ← smul_eq_mul, Pi.single_smul']

omit [Fintype ι] in
theorem axis_affine (y : ι → ℝ) (i : ι) (t : ℝ) :
    axis y i t = axis y i 0 + t • direction y i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [axis, direction]
  simp [axis, direction, h]

theorem axis_derivative (y : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (axis y i) (direction y i) t := by
  rw [show axis y i = fun s => axis y i 0 + s • direction y i from funext (axis_affine y i)]
  simpa using ((hasDerivAt_id' t).smul_const (direction y i)).const_add (axis y i 0)

theorem axis_norm (y : ι → ℝ) (i : ι) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖axis y i t‖ ≤ ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  apply le_trans _ (norm_le_pi_norm y j)
  by_cases h : j = i
  · subst j
    rw [axis, Function.update_self, norm_mul, Real.norm_eq_abs t, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [axis, Function.update_of_ne h]

theorem mono_axis (β : ι →₀ ℕ) (y : ι → ℝ) (i : ι) (t : ℝ) :
    mono β (axis y i t) = t ^ β i * mono β y := by
  unfold mono
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => y j ^ β j) (Finset.mem_univ i)]
  rw [axis, Function.update_self, mul_pow, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem mono_axis_le (hi : 0 < β i) (y : ι → ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |mono β (axis y i t)| ≤ t * |mono β y| := by
  rw [mono_axis, abs_mul, abs_pow, abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.1 ht.2 hi.ne') (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
