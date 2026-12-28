module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Positivity

/-! Fixed-degree evaluation of a word. The variable of the power series grades
the original displacement, already included in each coefficient. A second
variable, when needed, is kept in the coefficient ring. All radii below are
radii of finite polynomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries

variable {R : Type*} [CommRing R] (N : RingSeminorm R) (m : ℕ) (r : ℝ)

/-- Read the truncation of a series at one. The cutoff is inclusive. -/
def read (f : PowerSeries R) : R := ∑ i ∈ range (m+1), coeff i f

@[simp] theorem read_one : read m (1 : PowerSeries R) = 1 := by
  simp [read, coeff_one]

@[simp] theorem read_C (a : R) : read m (C a) = a := by
  simp [read, coeff_C]

theorem read_add (f g : PowerSeries R) : read m (f + g) = read m f + read m g := by
  simp [read, sum_add_distrib]

theorem read_sub (f g : PowerSeries R) : read m (f - g) = read m f - read m g := by
  simp [read, sum_sub_distrib]

theorem read_mul (f g : PowerSeries R) :
    read m (f*g) = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i), coeff i f * coeff j g := by
  simp only [read, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_range_diag_flip _ fun i j => coeff i f * coeff j g

theorem read_mul_sub (f g : PowerSeries R) :
    read m f * read m g - read m (f*g) =
      ∑ i ∈ range (m+1), ∑ j ∈ Ico (m+1-i) (m+1), coeff i f * coeff j g := by
  rw [read_mul, read, read, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, sum_Ico_eq_sub _ (Nat.sub_le _ _)]

theorem weight_mul (f g : PowerSeries R) :
    (∑ d ∈ range (m+1), N (coeff d (f*g)) * |r|^d) ≤
      (∑ i ∈ range (m+1), N (coeff i f) * |r|^i) *
        ∑ j ∈ range (m+1), N (coeff j g) * |r|^j := by
  let a (i j : ℕ) := N (coeff i f) * |r|^i * (N (coeff j g) * |r|^j)
  calc
    _ ≤ ∑ d ∈ range (m+1), ∑ i ∈ range (d+1), a i (d-i) := by
      refine sum_le_sum fun d _ => ?_
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine (mul_le_mul_of_nonneg_right (map_sum_le_sum _ _ _) (by positivity)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      have h : i + (d-i) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
      refine (mul_le_mul_of_nonneg_right (map_mul_le_mul N _ _) (by positivity)).trans_eq ?_
      dsimp [a]
      rw [mul_mul_mul_comm (N (coeff i f)) (|r|^i), ← pow_add, h]
    _ = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i), a i j := sum_range_diag_flip _ a
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) ?_
      intro j _ _
      exact mul_nonneg (mul_nonneg (apply_nonneg _ _) (by positivity))
        (mul_nonneg (apply_nonneg _ _) (by positivity))

/-- The coefficient ℓ¹ seminorm after dilation and truncation. It can be
iterated for an outer displacement and an inner test direction. -/
def radius : RingSeminorm (PowerSeries R) where
  toFun f := ∑ i ∈ range (m+1), N (coeff i f) * |r|^i
  map_zero' := by simp
  neg' := by intro f; simp
  add_le' := by
    intro f g
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add N _ _) (by positivity)
  mul_le' := weight_mul N m r

theorem radius_eq (f : PowerSeries R) :
    radius N m r f = ∑ i ∈ range (m+1), N (coeff i f) * |r|^i := rfl

@[simp] theorem radius_C (a : R) : radius N m r (C a) = N a := by
  simp [radius_eq, coeff_C, apply_ite N, ite_mul]

@[simp] theorem radius_one : radius N m r 1 = N 1 := by
  simpa using radius_C N m r 1

theorem coeff_le_radius {i : ℕ} (hi : i ≤ m) (f : PowerSeries R) :
    N (coeff i f) * |r|^i ≤ radius N m r f :=
  single_le_sum (f := fun j => N (coeff j f) * |r|^j)
    (fun _ _ => mul_nonneg (apply_nonneg _ _) (by positivity))
    (mem_range.mpr (Nat.lt_succ_of_le hi))

variable {r}

theorem read_le_radius (hr : 1 ≤ r) (f : PowerSeries R) : N (read m f) ≤ radius N m r f := by
  refine (map_sum_le_sum _ _ _).trans (sum_le_sum fun i _ => ?_)
  exact le_mul_of_one_le_right (apply_nonneg _ _) (one_le_pow₀ (hr.trans (le_abs_self r)))

/-- The triangle omitted by the cutoff comes with at least m+1 factors
of the inverse dilation. This estimate does not use a convergence radius. -/
theorem read_mul_error (hr : 1 ≤ r) (f g : PowerSeries R) :
    N (read m f * read m g - read m (f*g)) ≤
      (r⁻¹)^(m+1) * (radius N m r f * radius N m r g) := by
  have hr' := zero_lt_one.trans_le hr

  rw [read_mul_sub, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hr' _),
    radius_eq, radius_eq, abs_of_pos hr', sum_mul]
  refine (mul_le_mul_of_nonneg_right (map_sum_le_sum _ _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_right (map_sum_le_sum _ _ _) (by positivity)).trans ?_
  rw [sum_mul, mul_sum]
  have hsub : Ico (m+1-i) (m+1) ⊆ range (m+1) :=
    fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine sum_le_sum fun j hj => ?_
    have hji := (mem_Ico.mp hj).1
    rw [mul_mul_mul_comm (N (coeff i f)) (r^i), ← pow_add]
    exact mul_le_mul (map_mul_le_mul _ _ _) (pow_le_pow_right₀ hr (by omega))
      (by positivity) (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  · intro j _ _
    exact mul_nonneg (mul_nonneg (apply_nonneg _ _) (by positivity))
      (mul_nonneg (apply_nonneg _ _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
