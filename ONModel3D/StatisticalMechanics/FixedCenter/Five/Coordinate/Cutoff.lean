module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! A smooth cutoff, linear near zero and constant above one. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Filter Set Real
open scoped ContDiff Topology

def chi (x : ℝ) := x + (1 - x) * Real.smoothTransition (2 * x - 1)

theorem chi_smooth : ContDiff ℝ ∞ chi := by
  unfold chi
  exact contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem chi_deriv_smooth : ContDiff ℝ ∞ (deriv chi) :=
  ((contDiff_infty_iff_deriv (𝕜 := ℝ)).mp chi_smooth).2

theorem hasDerivAt_chi (x : ℝ) : HasDerivAt chi (deriv chi x) x :=
  (chi_smooth.differentiable (by simp) x).hasDerivAt

theorem hasDerivAt_deriv_chi (x : ℝ) : HasDerivAt (deriv chi) (deriv (deriv chi) x) x :=
  (chi_deriv_smooth.differentiable (by simp) x).hasDerivAt

variable {x : ℝ}

theorem chi_eq_self (hx : x ≤ 1 / 2) : chi x = x := by
  rw [chi, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

@[simp] theorem chi_zero : chi 0 = 0 := chi_eq_self (by norm_num)

theorem chi_eq_one (hx : 1 ≤ x) : chi x = 1 := by
  rw [chi, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem chi_le_one (x : ℝ) : chi x ≤ 1 := by
  rcases le_total 1 x with h | h
  · exact (chi_eq_one h).le
  unfold chi
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr h)
    (Real.smoothTransition.le_one (2 * x - 1))]

theorem le_chi (hx : x ≤ 1) : x ≤ chi x :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) (Real.smoothTransition.nonneg _))

theorem chi_pos (hx : 0 < x) : 0 < chi x := by
  rcases le_total 1 x with h | h
  · rw [chi_eq_one h]
    exact zero_lt_one
  exact hx.trans_le (le_chi h)

theorem chi_nonneg (hx : 0 ≤ x) : 0 ≤ chi x := by
  rcases hx.eq_or_lt with rfl | h
  · exact chi_zero.ge
  exact (chi_pos h).le

theorem chi_le_two_mul (hx : 0 ≤ x) : chi x ≤ 2 * x := by
  rcases le_total x (1 / 2) with h | h
  · rw [chi_eq_self h]
    linarith
  exact (chi_le_one x).trans (by linarith)

theorem exists_bound : ∃ C : ℝ, 2 ≤ C ∧
    ∀ x : ℝ, 0 ≤ x → |deriv chi x| ≤ C ∧ |deriv (deriv chi) x| ≤ C := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    chi_deriv_smooth.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (chi_deriv_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 2 (max A B), le_max_left _ _, fun x hx => ?_⟩
  rcases le_or_gt x 1 with h | h
  · exact ⟨(hA _ ⟨hx, h⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB _ ⟨hx, h⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have he : chi =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with t ht using chi_eq_one (le_of_lt ht)
  have he' : deriv chi =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [he.deriv] with t ht using ht.trans (deriv_const t 1)
  rw [he'.self_of_nhds, he'.deriv_eq, deriv_const, abs_zero]
  exact ⟨le_max_of_le_left (by norm_num), le_max_of_le_left (by norm_num)⟩

/-- A fixed dimension-independent bound for both derivatives of `chi`. -/
def bound : ℝ := exists_bound.choose

theorem two_le_bound : 2 ≤ bound := exists_bound.choose_spec.1

theorem bound_pos : 0 < bound := lt_of_lt_of_le (by norm_num) two_le_bound

theorem abs_deriv_chi_le (hx : 0 ≤ x) : |deriv chi x| ≤ bound :=
  (exists_bound.choose_spec.2 x hx).1

theorem abs_deriv2_chi_le (hx : 0 ≤ x) : |deriv (deriv chi) x| ≤ bound :=
  (exists_bound.choose_spec.2 x hx).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
