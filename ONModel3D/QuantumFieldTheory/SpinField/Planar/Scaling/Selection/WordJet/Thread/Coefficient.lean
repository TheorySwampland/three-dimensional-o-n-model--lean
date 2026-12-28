module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sparse-record moments at fixed degree. A sample-dependent radius
makes all local changes summable with sum at most one half. Recovering
a coefficient costs a fixed power of a sum of local sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Finset PowerSeries

variable {R : Type*} [CommRing R] {N : RingSeminorm R} {m n : ℕ} {r : ℝ}

theorem shrink (hr : 0 ≤ r) (hu : r ≤ 1) (f : PowerSeries R) :
    radius N m r f ≤ radius N m 1 f := by
  rw [radius_eq, radius_eq, abs_of_nonneg hr, abs_one]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr hu _) (apply_nonneg _ _)

theorem shrink_unit (hr : 0 ≤ r) (hu : r ≤ 1) {f : PowerSeries R} (hf : coeff 0 f = 1) :
    radius N m r (f-1) ≤ r * radius N m 1 f := by
  rw [radius_eq, radius_eq, sum_range_succ', sum_range_succ', abs_of_nonneg hr]
  simp only [map_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte, hf, sub_self, map_zero,
    add_zero, sub_zero, pow_zero, mul_one, abs_one, one_pow]
  rw [mul_add, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (mul_nonneg hr (apply_nonneg _ _))
  rw [mul_comm r, pow_succ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr (pow_le_one₀ hr hu)) (apply_nonneg _ _)

namespace Chain

variable (v : Chain (PowerSeries R)) (N : RingSeminorm R) (n m : ℕ)

/-- The full prefix does not occur in the local size except through
its initial row and the multiplicative separation error. -/
def localSize : Option ℕ → ℝ
  | none => 1 + radius N m 1 (v.full 0)
  | some i => radius N m 1 (v.defect i) + radius N m 1 (v.added i) + radius N m 1 (v.near i)

def budget : ℝ := ∑ i ∈ (range n).insertNone, v.localSize N m i

def Normalized : Prop :=
  ∀ i < n, coeff 0 (v.added i) = 1 ∧ coeff 0 (v.near i) = 1

theorem localSize_nonneg (i : Option ℕ) : 0 ≤ v.localSize N m i := by
  cases i with
  | none => exact add_nonneg zero_le_one (apply_nonneg _ _)
  | some _ => exact add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (apply_nonneg _ _)

theorem one_le_budget : 1 ≤ v.budget N n m :=
  (show 1 ≤ v.localSize N m none from le_add_of_nonneg_right (apply_nonneg _ _)).trans
    (single_le_sum (fun i _ => v.localSize_nonneg N m i) none_mem_insertNone)

theorem budget_eq :
    v.budget N n m = 1 + radius N m 1 (v.full 0) + v.loss (radius N m 1) n +
      ∑ i ∈ range n, (radius N m 1 (v.added i) + radius N m 1 (v.near i)) := by
  rw [budget, sum_insertNone]
  simp only [localSize, loss, sum_add_distrib, add_assoc]

theorem root_loss (hr : 0 ≤ r) (hu : r ≤ 1) :
    radius N m r (v.full 0) + v.loss (radius N m r) n ≤ v.budget N n m := by
  rw [budget_eq]
  refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) ?_
  · exact (shrink hr hu _).trans (le_add_of_nonneg_left zero_le_one)
  · exact sum_le_sum fun i _ => shrink hr hu _
  · exact sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

theorem drift_le (hr : 0 ≤ r) (hu : r ≤ 1) (h : v.Normalized n) :
    v.drift (radius N m r) n ≤ r * v.budget N n m := by
  rw [budget_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg (add_nonneg zero_le_one (apply_nonneg _ _)) (v.loss_nonneg _ _))) hr)
  rw [drift, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_add]
  exact add_le_add (shrink_unit hr hu (h i (mem_range.mp hi)).1)
    (shrink_unit hr hu (h i (mem_range.mp hi)).2)

theorem coefficient (h : v.Normalized n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) :
    N (coeff j (v.full i)) ≤ (2 * v.budget N n m)^(j+1) := by
  let A := v.budget N n m
  have hA : 1 ≤ A := v.one_le_budget N n m
  have h₀ : 1 ≤ 2*A := by linarith only [hA]
  have hpos := zero_lt_one.trans_le h₀
  have hr := inv_nonneg.mpr hpos.le
  have hu := inv_le_one_of_one_le₀ h₀
  have h₁ : v.drift (radius N m (2*A)⁻¹) n ≤ 1/2 := by
    refine (v.drift_le N n m hr hu h).trans ?_
    rw [inv_mul_le_iff₀ hpos]
    change A ≤ _
    exact le_of_eq (by ring)
  have h₂ := (v.bound _ n h₁ hi).trans
    (mul_le_mul_of_nonneg_left (v.root_loss N n m hr hu) (by norm_num))
  have h₃ := (coeff_le_radius N m _ hj _).trans h₂
  rw [abs_of_nonneg hr, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hpos _)] at h₃
  rw [pow_succ', show v.budget N n m = A from rfl]
  exact h₃

end Chain

/-- The transfer of all fixed moments through a polynomial number of
record extensions. The density of the full record need not be bounded
pointwise on its support. -/
theorem moment {Ω : Type*} {s : Finset Ω} {q : Ω → ℝ}
    (hq : ∀ x ∈ s, 0 ≤ q x) (v : Ω → Chain (PowerSeries R))
    (h : ∀ x ∈ s, (v x).Normalized n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m)
    (p : ℕ) {K : ℝ}
    (hl : ∀ y ∈ (range n).insertNone,
      ∑ x ∈ s, q x * ((v x).localSize N m y)^((j+1)*p) ≤ K) :
    ∑ x ∈ s, q x * N (coeff j ((v x).full i))^p ≤
      2^((j+1)*p) * ((n+1:ℝ)^((j+1)*p+1) * K) := by
  have hc := sum_moment hq insertNone_nonempty (fun x y => (v x).localSize N m y)
    (fun x _ y _ => (v x).localSize_nonneg N m y) hl
  rw [card_insertNone, card_range, Nat.cast_add, Nat.cast_one] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm, ← mul_pow, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _)
    ((v x).coefficient N n m (h x hx) hi hj) _) (hq x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
