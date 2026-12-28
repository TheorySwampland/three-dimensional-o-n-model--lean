module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Nested
import Mathlib.Algebra.Order.Field.GeomSum

/-! A common stopping rule for point splitting and lattice contact.
The last ball includes every inner shell as well as exact coincidences.
The sum is over physical radii and does not require monotone meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

/-- Physical scale of the j-th center exclusion. -/
def shellSize (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

theorem shellSize_pos (j : ℕ) : 0 < shellSize j :=
  pow_pos (by norm_num) _

theorem shellSize_le_one (j : ℕ) : shellSize j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem shellSize_succ (j : ℕ) : shellSize (j+1) = shellSize j / 2 := by
  rw [shellSize, pow_succ, shellSize, ← div_eq_mul_one_div]

theorem shellSize_anti : Antitone shellSize :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem shellSize_power (j : ℕ) (ξ : ℝ) :
    shellSize j ^ ξ = ((1 / 2 : ℝ) ^ ξ) ^ j := by
  rw [shellSize, ← Real.rpow_natCast_mul (by norm_num), mul_comm (j : ℝ),
    Real.rpow_mul_natCast (by norm_num)]

/-- The deleted contribution at scale j is compared to the next one
only while that next scale still lies above the physical stencil size. -/
def ShellBound (F : ℕ → ℝ) (ρ C ξ : ℝ) : Prop :=
  ∀ j, ρ ≤ shellSize j →
    (ρ ≤ shellSize (j+1) → |F (j+1) - F j| ≤ C * shellSize j ^ ξ) ∧
    (shellSize (j+1) < ρ → |F j| ≤ C * shellSize j ^ ξ)

variable {F : ℕ → ℝ} {ρ C ξ : ℝ}

theorem ShellBound.bound (h : ShellBound F ρ C ξ) (hρ : 0 < ρ) (hC : 0 ≤ C) (hξ : 0 < ξ)
    {j : ℕ} (hj : ρ ≤ shellSize j) :
    |F j| ≤ C * shellSize j ^ ξ +
      C * (shellSize j ^ ξ / (1 - (1 / 2 : ℝ) ^ ξ)) := by
  obtain ⟨m, hm, hu⟩ := exists_nat_pow_near_of_lt_one hρ (hj.trans (shellSize_le_one j))
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  change shellSize (m+1) < ρ at hm
  change ρ ≤ shellSize m at hu
  have hjm : j ≤ m := le_of_not_gt fun hjm =>
    (not_le.mpr hm) (hj.trans (shellSize_anti hjm))
  have hlast := ((h m hu).2 hm).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (shellSize_pos _).le (shellSize_anti hjm) hξ.le) hC)
  have hed : F j = F m - ∑ i ∈ Finset.Ico j m, (F (i+1) - F i) := by
    rw [Finset.sum_Ico_sub F hjm, sub_sub_cancel]
  rw [hed]
  refine (abs_sub _ _).trans (add_le_add hlast ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [shellSize_power]
  have hp := geom_sum_Ico_le_of_lt_one (m := j) (n := m)
    (Real.rpow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) ξ)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hξ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have him : i < m := (Finset.mem_Ico.mp hi).2
  rw [← shellSize_power]
  exact (h i (hu.trans (shellSize_anti him.le))).1 (hu.trans (shellSize_anti him))

/-- The scale bound holds down to the innermost ball. Let the regularization
parameter tend to zero first and then send the center radius to zero. -/
theorem small_shell_tail {ι : Type*} {l : Filter ι} {E : ι → ℕ → ℝ} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hp : ∀ᶠ k in l, 0 < r k)
    (hC : 0 ≤ C) (hξ : 0 < ξ) (h : ∀ᶠ k in l, ShellBound (E k) (r k) C ξ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ k in l, |E k j| < ε := by
  intro ε hε
  have hu : Tendsto (fun j => shellSize j ^ ξ) atTop (𝓝 0) := by
    simp only [shellSize_power]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hξ)
  have ht := (hu.const_mul C).add ((hu.div_const (1 - (1 / 2 : ℝ) ^ ξ)).const_mul C)
  rw [mul_zero, zero_div, mul_zero, zero_add] at ht
  filter_upwards [ht.eventually_lt_const hε] with j hj
  filter_upwards [hr.eventually_le_const (shellSize_pos j), hp, h] with k hk hk' he
  exact (he.bound hk' hC hξ hk).trans_lt hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
