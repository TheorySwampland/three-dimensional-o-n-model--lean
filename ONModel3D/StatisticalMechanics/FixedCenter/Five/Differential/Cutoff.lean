module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bregman
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Shortfall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Large displacements pay directly for the exceptional event. A coordinate
with ratio greater than two is then tested only below the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open Set Heat

variable {c : ℝ → ℝ} {h L : ℝ}

/-- The cost of any displacement above half the cutoff. -/
theorem cost_ge (hc : RegularCost c L) (hh : 0 < h)
    (hflat : ∀ t ∈ Icc 0 h, deriv (deriv c) t = 1) {x : ℝ} (hx : h / 2 ≤ x) :
    h ^ 2 / 8 ≤ c x := by
  have hh2 : 0 < h / 2 := by positivity
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (deriv c) (deriv (deriv c)) hh2
    hc.continuous_deriv.continuousOn (fun x _ => hc.hasDerivAt_deriv x)
  rw [hflat t ⟨ht.1.le, by linarith [ht.2]⟩, hc.stationary, sub_zero, sub_zero,
    eq_div_iff hh2.ne', one_mul] at he
  have h1 : h / 2 ≤ deriv c x := he.trans_le (hc.strictMono_deriv.monotone hx)
  linarith only [pow_le_pow_left₀ hh2.le h1 2, hc.deriv_sq_le x]

theorem exception_point (hc : RegularCost c L) (hh : 0 < h)
    (hflat : ∀ t ∈ Icc 0 h, deriv (deriv c) t = 1) (x y : ℝ) :
    (if h ≤ x - y ∨ 2 * y < x then (1:ℝ) else 0) ≤ 8 / h ^ 2 * c (x - y) + small h x y := by
  have h1 : 0 ≤ 8 / h ^ 2 * c (x - y) := mul_nonneg (by positivity) (hc.nonneg _)
  have h2 := (small_bounds h x y).1
  split
  · rename_i he
    by_cases hxy : h / 2 ≤ x - y
    · refine (le_trans ?_ (le_add_of_nonneg_right h2))
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [cost_ge hc hh hflat hxy]
    · have h3 : x ≤ h ∧ 2 * y < x := by
        rcases he with he | he
        · exfalso; linarith
        · exact ⟨by linarith, he⟩
      rw [small, ite_eq_left h3]
      exact le_add_of_nonneg_left h1
  · exact add_nonneg h1 h2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
