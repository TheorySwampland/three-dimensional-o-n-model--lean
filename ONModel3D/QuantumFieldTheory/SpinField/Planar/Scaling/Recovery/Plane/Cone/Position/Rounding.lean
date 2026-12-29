module

public import UniqueCFT.Entropy.SweepCell
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open Filter UniqueCFT.Entropy
open scoped Topology

private def coordinate (y : ℂ) (i : Fin 2) : ℝ :=
  if i = 0 then y.re else y.im

private def truncate (r : ℝ) : ℤ :=
  if 0 ≤ r then ⌊r⌋ else ⌈r⌉

private theorem truncate_abs (r : ℝ) : |(truncate r : ℝ)| ≤ |r| := by
  by_cases hr : 0 ≤ r
  · have h : (0 : ℤ) ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
    rw [truncate, ite_eq_left hr, abs_of_nonneg (show 0 ≤ (⌊r⌋ : ℝ) by exact_mod_cast h),
      abs_of_nonneg hr]
    exact Int.floor_le r
  · have hn : r ≤ 0 := le_of_not_ge hr
    have h : ⌈r⌉ ≤ (0 : ℤ) := Int.ceil_nonpos.mpr hn
    rw [truncate, ite_eq_right hr, abs_of_nonpos (show (⌈r⌉ : ℝ) ≤ 0 by exact_mod_cast h),
      abs_of_nonpos hn]
    exact neg_le_neg (Int.le_ceil r)

private theorem truncate_error (r : ℝ) : |(truncate r : ℝ) - r| ≤ 1 := by
  by_cases hr : 0 ≤ r
  · rw [truncate, ite_eq_left hr]
    exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one r],
      by linarith only [Int.floor_le r]⟩
  · rw [truncate, ite_eq_right hr]
    exact abs_le.mpr ⟨by linarith only [Int.le_ceil r],
      by linarith only [Int.ceil_lt_add_one r]⟩

private theorem truncate_add_error (a b : ℝ) :
    |((truncate (a+b) - truncate a - truncate b : ℤ) : ℝ)| ≤ 3 := by
  have h :
      ((truncate (a+b) - truncate a - truncate b : ℤ) : ℝ) =
        ((truncate (a+b) : ℝ) - (a+b)) -
          ((truncate a : ℝ) - a) - ((truncate b : ℝ) - b) := by
    push_cast
    ring
  rw [h]
  calc
    _ ≤ |((truncate (a+b) : ℝ) - (a+b)) - ((truncate a : ℝ) - a)| +
        |(truncate b : ℝ) - b| := abs_sub _ _
    _ ≤ (1 + 1) + 1 :=
      add_le_add ((abs_sub _ _).trans (add_le_add (truncate_error _) (truncate_error _)))
        (truncate_error _)
    _ = _ := by norm_num

/-- Round a physical displacement toward zero in each horizontal coordinate. -/
def halfSteps (t : ℕ → ℝ) (y : ℂ) (n : ℕ) : Sweep.Site := fun i =>
  let r := (if i = 0 then y.re else y.im) * Real.exp (t n) / 2
  if 0 ≤ r then ⌊r⌋ else ⌈r⌉

private theorem halfSteps_eq (t : ℕ → ℝ) (y : ℂ) (n : ℕ) (i : Fin 2) :
    halfSteps t y n i = truncate (coordinate y i * Real.exp (t n) / 2) := rfl

theorem halfSteps_bound (t : ℕ → ℝ) (y : ℂ) (n : ℕ) (i : Fin 2) :
    |(halfSteps t y n i : ℝ)| ≤ ‖y‖ * Real.exp (t n) := by
  have hc : |coordinate y i| ≤ ‖y‖ := by
    unfold coordinate
    split
    · exact Complex.abs_re_le_norm y
    · exact Complex.abs_im_le_norm y
  rw [halfSteps_eq]
  refine (truncate_abs _).trans ?_
  have he := (Real.exp_pos (t n)).le
  rw [abs_div, abs_mul, abs_of_nonneg he, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  exact (div_le_self (mul_nonneg (abs_nonneg _) he) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hc he)

theorem halfSteps_limit {t : ℕ → ℝ} {U : Ultrafilter ℕ} (ht : Tendsto t U atTop)
    (y : ℂ) (i : Fin 2) :
    Tendsto (fun n => 2 * (halfSteps t y n i : ℝ) / Real.exp (t n)) U
      (𝓝 (if i = 0 then y.re else y.im)) := by
  have hz : Tendsto (fun n => 2 / Real.exp (t n)) U (𝓝 0) := by
    simpa only [Real.exp_neg, div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul 2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun n => ‖2 * (halfSteps t y n i : ℝ) / Real.exp (t n) -
    coordinate y i‖) U (𝓝 0)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
  have h :
      2 * (halfSteps t y n i : ℝ) / Real.exp (t n) - coordinate y i =
        (2 / Real.exp (t n)) * ((halfSteps t y n i : ℝ) - coordinate y i * Real.exp (t n) / 2) := by
    field_simp [(Real.exp_pos (t n)).ne']
  have hp := div_nonneg zero_le_two (Real.exp_pos (t n)).le
  rw [Real.norm_eq_abs, h, abs_mul, abs_of_nonneg hp, halfSteps_eq]
  exact mul_le_of_le_one_right hp (truncate_error _)

theorem halfSteps_add {t : ℕ → ℝ} {U : Ultrafilter ℕ} (ht : Tendsto t U atTop)
    (y z : ℂ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n in U, ∀ i, |((halfSteps t (y+z) n i - halfSteps t y n i - halfSteps t z n i : ℤ) : ℝ)|
      ≤ C * Real.exp (t n) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop (3 / C)] with n hn i
  have hc : coordinate (y+z) i = coordinate y i + coordinate z i := by
    by_cases hi : i = 0 <;> simp [coordinate, hi]
  have ha :
      coordinate (y+z) i * Real.exp (t n) / 2 =
        coordinate y i * Real.exp (t n) / 2 + coordinate z i * Real.exp (t n) / 2 := by
    rw [hc, add_mul, add_div]
  rw [halfSteps_eq t (y+z), halfSteps_eq t y, halfSteps_eq t z, ha]
  change 3 / C ≤ Real.exp (t n) at hn
  exact (truncate_add_error _ _).trans (by simpa only [mul_comm C] using (div_le_iff₀ hC).mp hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
