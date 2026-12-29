module

public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! An extra number of time steps changes a heated positive contraction
by at most the ratio of the two step counts. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Gap

private theorem scalar_power {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {l : ℕ} (hl : 0 < l) (n : ℕ) :
    ‖t^(l+n) - t^l‖ ≤ (n:ℝ)/l := by
  have h₁ (k : ℕ) : (k:ℝ)*t^k*(1-t) ≤ 1-t^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      calc
        _ = ((k:ℝ)+1)*t^k*(1-t)*t := by ring
        _ ≤ ((k:ℝ)+1)*t^k*(1-t) :=
          mul_le_of_le_one_right (mul_nonneg (by positivity) (sub_nonneg.mpr ht₁)) ht₁
        _ = (k:ℝ)*t^k*(1-t)+t^k*(1-t) := by ring
        _ ≤ (1-t^k)+t^k*(1-t) := add_le_add ih le_rfl
        _ = _ := by ring
  have h₂ (k : ℕ) : 1-t^k ≤ (k:ℝ)*(1-t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      calc
        1-t^k*t = (1-t^k)+t^k*(1-t) := by ring
        _ ≤ (k:ℝ)*(1-t)+1*(1-t) :=
          add_le_add ih (mul_le_mul_of_nonneg_right (pow_le_one₀ ht₀ ht₁) (sub_nonneg.mpr ht₁))
        _ = _ := by ring
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have ht : t^l*(1-t) ≤ 1/(l:ℝ) := by
    apply (le_div_iff₀ hl').mpr
    calc
      _ = (l:ℝ)*t^l*(1-t) := by ring
      _ ≤ 1-t^l := h₁ l
      _ ≤ 1 := sub_le_self _ (pow_nonneg ht₀ _)
  rw [Real.norm_eq_abs,pow_add,abs_of_nonpos
    (sub_nonpos.mpr (mul_le_of_le_one_right (pow_nonneg ht₀ _) (pow_le_one₀ ht₀ ht₁)))]
  calc
    _ = t^l*(1-t^n) := by ring
    _ ≤ t^l*((n:ℝ)*(1-t)) := mul_le_mul_of_nonneg_left (h₂ n) (pow_nonneg ht₀ _)
    _ = (n:ℝ)*(t^l*(1-t)) := by ring
    _ ≤ (n:ℝ)*(1/(l:ℝ)) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    _ = _ := by rw [div_eq_mul_inv,one_mul,div_eq_mul_inv]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem power {A : H →L[ℂ] H} (hA : A.IsPositive) (hn : ‖A‖ ≤ 1) {l : ℕ} (hl : 0 < l) (n : ℕ) :
    ‖A^(l+n) - A^l‖ ≤ (n:ℝ)/l := by
  have ha := (ContinuousLinearMap.isPositive_iff' A).mp hA |>.1
  rw [← cfc_pow_id (R := ℝ) A (l+n) ha,← cfc_pow_id (R := ℝ) A l ha,
    ← cfc_sub _ _ _ (by fun_prop) (by fun_prop)]
  apply norm_cfc_le (by positivity)
  intro t ht
  have ht₀ : 0 ≤ t := spectrum_nonneg_of_nonneg hA.nonneg ht
  have ht₁ : t ≤ 1 := by
    have h := (spectrum.norm_le_norm_of_mem ht).trans hn
    rwa [Real.norm_of_nonneg ht₀] at h
  exact scalar_power ht₀ ht₁ hl n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Gap
end
