module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Cotangent
import Mathlib.Tactic

/-! Pairing opposite integers recovers the full two-sided resolvent, including the zero mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Complex
variable {a : ℝ}

def bose (a : ℝ) := (Real.exp (-(2 * π * a)) + 1) / (1 - Real.exp (-(2 * π * a)))

theorem positive_circle (ha : 0 < a) :
    HasSum (fun n : ℕ => 1 / (a^2 + ((n : ℝ) + 1)^2)) ((π * bose a - 1 / a) / (2*a)) := by
  have hi := imaginary_regular ha
  have h := Complex.hasSum_im ((summable_cotTerm hi).hasSum_iff_tendsto_nat.mpr
    (tendsto_logDeriv_euler_cot_sub hi))
  simp only [imaginary_term, imaginary_cotangent] at h
  have he := h.div_const (-2*a)
  change HasSum _ ((-π * bose a + 1 / a) / (-2*a)) at he
  rw [show (-π * bose a + 1 / a) / (-2*a) = (π * bose a - 1 / a) / (2*a) by ring] at he
  refine he.congr_fun fun n => ?_
  rw [mul_div_cancel_left₀ _ (by positivity : -2*a ≠ 0)]

theorem integer_circle (ha : 0 < a) :
    HasSum (fun j : ℤ => 1 / (a^2 + (j:ℝ)^2)) (π * bose a / a) := by
  let f (j : ℤ) := 1 / (a^2 + (j:ℝ)^2)
  let z := (π * bose a - 1 / a) / (2*a)
  have h₁ : HasSum (fun n : ℕ => f (n+1 : ℕ)) z :=
    (positive_circle ha).congr_fun fun n => by simp [f]
  have h₂ : HasSum (fun n : ℕ => f (-(n+1 : ℤ))) z :=
    (positive_circle ha).congr_fun fun n => by simp [f]; ring
  have h₀ := (hasSum_nat_add_iff (f := fun n : ℕ => f n) 1).mp h₁
  have h := HasSum.of_nat_of_neg_add_one (f := f) h₀ h₂
  have he : z + (∑ i ∈ Finset.range 1, f i) + z = π * bose a / a := by
    simp only [Finset.sum_range_one, Nat.cast_zero, f, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, z]
    field_simp
    ring
  rw [he] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
