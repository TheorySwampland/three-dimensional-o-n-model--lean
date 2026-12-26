module

public import ONModel3D.StatisticalMechanics.Cylinder.Rank.Equation
import Mathlib.Tactic

/-! The slot expansion at a largest coefficient bounds the Casimir from above. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank

open Finset
open scoped ComplexConjugate

variable {N d : ℕ+} {n : ℕ} {R : Action N d} {c : ℝ}

theorem largest {x : Tensor N (Fin n)} (hx : x ≠ 0) :
    ∃ p, 0 < ‖x p‖ ∧ ∀ q, ‖x q‖ ≤ ‖x p‖ := by
  obtain ⟨p, _, hp⟩ := exists_max_image univ (fun p => ‖x p‖) univ_nonempty
  refine ⟨p, ?_, fun q => hp q (mem_univ q)⟩
  by_contra! h
  exact hx (funext fun q => norm_le_zero_iff.mp ((hp q (mem_univ q)).trans h))

theorem norm_exchange_sum (x : Tensor N (Fin n)) (p : Fin n → Fin N)
    (hp : ∀ q, ‖x q‖ ≤ ‖x p‖) :
    ‖∑ a, ∑ b, exchange x p a b‖ ≤
      n * (((N.val : ℝ) - 1) * ‖x p‖ + n * ‖x p‖) := by
  have he (a b : Fin n) :
      ‖exchange x p a b‖ ≤ (if a = b then ((N.val : ℝ) - 1) * ‖x p‖ else 0) + ‖x p‖ := by
    by_cases h : a = b
    · subst b
      simp [exchange]
      linarith
    simp only [exchange, ite_eq_right h, zero_add]
    exact hp _
  calc
    _ ≤ ∑ a, ∑ b, ‖exchange x p a b‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ a : Fin n, ∑ b : Fin n,
          ((if a = b then ((N.val : ℝ) - 1) * ‖x p‖ else 0) + ‖x p‖) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => he a b
    _ = _ := by simp [sum_add_distrib, mul_add]

theorem Eigen.upper {x : Tensor N (Fin n)} (he : Eigen x c) (hx : x ≠ 0) (hc : 0 ≤ c) :
    c ≤ (n : ℝ) * ((N.val : ℝ) - 1) + n * (n - (1:ℝ)) := by
  obtain ⟨p, hpos, hp⟩ := largest hx
  have h := norm_exchange_sum x p hp
  have h₀ : 0 ≤ c + n := add_nonneg hc (Nat.cast_nonneg _)
  have h₁ : ‖(c:ℂ) + n‖ = c + n := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg h₀]
  rw [← exchange_sum, he p, norm_mul, h₁] at h
  apply le_of_mul_le_mul_right _ hpos
  linarith

theorem upper (hR : IsType R) (hc : HasCasimir R c) :
    c ≤ (Degree.least hR : ℝ) * ((N.val:ℝ) - 1) +
      Degree.least hR * (Degree.least hR - (1:ℝ)) := by
  obtain ⟨x, hx, he⟩ := exists_eigen hR hc
  exact he.upper hx (Casimir.nonneg hR hc)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank
end
