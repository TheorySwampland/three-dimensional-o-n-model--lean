module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Curvature
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform one-site bounds for the ordinary angular graph on the unit box.
Only the degree bound enters the Lipschitz constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Moderate.Coupling (tableSum)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {w : V → ℝ}

/-- Enlarging the one coordinate by a fixed amount dominates the second
derivative of the unnormalized partition function on the unit interval. -/
theorem secondTerm_le (h : Network u v J D) (t : E → ℝ) (hw : w ∈ Set.Icc 0 1) (i : V) :
    (∑' m, secondTerm u v J t w i m) ≤ Z u v J t (Function.update w i 3) := by
  have h1 : |w i| ≤ 1 := by rw [abs_of_nonneg (hw.1 i)]; exact hw.2 i
  refine hasSum_le (fun m => ?_) (summable_secondTerm h t hw.1 i).hasSum
    (hasSum_term u v J t (update_nonneg hw.1 i (by norm_num)))
  have ha := norm_secondTerm_le h t hw.1 i h1 (fun m =>
    (abs_of_nonneg (rest_nonneg h t hw.1 i m)).le) m
  rw [Real.norm_eq_abs, abs_of_nonneg (secondTerm_nonneg h t hw.1 i m),
    show (1 : ℝ) + 2 = 3 by norm_num] at ha
  exact ha

theorem curvature_le (h : Network u v J D) (hw : w ∈ Set.Icc 0 1) (i : V) :
    |curvature u v J 0 w i| ≤ Real.exp (D ^ 2 / 2 * 3) + (D ^ 2 / 2) ^ 2 := by
  have hp := Z_pos h 0 w
  have h₀ : tableSum u v J (Function.update w i 0) ≤ Z u v J 0 w := by
    have hh := coeff_test h 0 hw.1 i 0 (show 0 ≤ w i from hw.1 i)
    rw [coeff_zero h 0 hw.1 i, Z_zero, pow_zero, mul_one, Function.update_eq_self] at hh
    exact hh
  rw [curvature]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · have hn : 0 ≤ ∑' m, secondTerm u v J 0 w i m :=
      tsum_nonneg (secondTerm_nonneg h 0 hw.1 i)
    rw [abs_of_nonneg (div_nonneg hn hp.le), div_le_iff₀ hp]
    refine (secondTerm_le h 0 hw i).trans ?_
    rw [Z_zero]
    exact (tableSum_update_le h hw i (by norm_num : (0:ℝ) ≤ 3)).trans
      (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le)
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (slope_nonneg h 0 hw.1 i) (slope_le h hw i) _

theorem slope_lipschitz (D : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ},
      Network u v J D → ∀ {w : V → ℝ}, w ∈ Set.Icc 0 1 → ∀ (i : V) (s t : ℝ),
        s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
          |slope u v J 0 (Function.update w i s) i - slope u v J 0 (Function.update w i t) i| ≤
            C * |s - t| := by
  refine ⟨Real.exp (D ^ 2 / 2 * 3) + (D ^ 2 / 2) ^ 2, by positivity, ?_⟩
  intro V E _ _ _ u v J h w hw i s t hs ht
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (0:ℝ) 1) (f := fun z => slope u v J 0 (Function.update w i z) i)
    (f' := fun z => curvature u v J 0 (Function.update w i z) i)
    (fun z hz => (deriv_slope h 0 hw.1 i hz.1).mono Set.Icc_subset_Ici_self)
    (fun z hz => ?_) ht hs
  rw [Real.norm_eq_abs]
  exact curvature_le h (update_mem hw i hz) i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
