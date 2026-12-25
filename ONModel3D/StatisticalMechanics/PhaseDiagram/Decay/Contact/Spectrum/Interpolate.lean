module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic

/-! A coefficient of a polynomial of bounded degree from its values at finitely many
points of the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Polynomial Finset

/-- The coefficients are bounded by the values at nine points of the unit interval. -/
theorem exists_coeff_bound (d m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℂ[X]) (Q : ℝ),
    p.natDegree ≤ d → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖p.eval (x : ℂ)‖ ≤ Q) → ‖p.coeff m‖ ≤ C * Q := by
  let s := range (d + 1)
  let w (n : ℕ) : ℂ := ((n / (d + 1) : ℝ) : ℂ)
  have hw : Set.InjOn w s := by
    intro a _ b _ h
    have h' : (a / (d + 1) : ℝ) = b / (d + 1) := Complex.ofReal_injective h
    have hd : (d + 1 : ℝ) ≠ 0 := by positivity
    rw [div_left_inj₀ hd] at h'
    exact_mod_cast h'
  refine ⟨∑ n ∈ s, ‖(Lagrange.basis s w n).coeff m‖, sum_nonneg fun _ _ => norm_nonneg _,
    fun p Q hp hQ => ?_⟩
  have hd : p.degree < #s := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    simp only [s, card_range]
    exact_mod_cast Nat.lt_succ_of_le hp
  have he := Lagrange.eq_interpolate hw hd
  have hc := congrArg (fun q : ℂ[X] => q.coeff m) he
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at hc
  rw [hc, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (hQ _ (by positivity) ?_) (norm_nonneg _)
  rw [div_le_one (by positivity)]
  have := mem_range.mp hn
  exact_mod_cast this.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
