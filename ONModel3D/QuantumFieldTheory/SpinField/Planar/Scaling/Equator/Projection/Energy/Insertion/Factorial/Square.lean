module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Factorial
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound for the concatenated word gives a bound for the norm of
the original word, with the same factorial exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

private theorem double_factorial (n : ℕ) :
    (2*n).factorial ≤ 4^n * n.factorial^2 := by
  have hn : n ≤ 2*n := by omega
  have he := Nat.choose_mul_factorial_mul_factorial hn
  rw [show 2*n-n = n by omega, Nat.mul_assoc, ← Nat.pow_two,
    ← Nat.centralBinom_eq_two_mul_choose] at he
  rw [← he]
  exact Nat.mul_le_mul_right _ (Nat.centralBinom_le_four_pow n)

theorem word_bound_of_sq {D s x : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) {n : ℕ}
    (h : x^2 ≤ D^(2*n) * ((2*n).factorial:ℝ)^s) :
    x ≤ (D * (2:ℝ)^s)^n * (n.factorial:ℝ)^s := by
  have pow_rpow (a : ℝ) (ha : 0 ≤ a) (m : ℕ) : (a^m)^s = (a^s)^m := by
    rw [← Real.rpow_natCast a m, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul_natCast ha]
  have hf : ((2*n).factorial:ℝ) ≤ (4:ℝ)^n * (n.factorial:ℝ)^2 := by
    exact_mod_cast double_factorial n
  have hd : ((2*n).factorial:ℝ)^s ≤ (((2:ℝ)^s)^n * (n.factorial:ℝ)^s)^2 := by
    calc
      _ ≤ ((4:ℝ)^n * (n.factorial:ℝ)^2)^s := Real.rpow_le_rpow (by positivity) hf hs
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), pow_rpow _ (by positivity),
          pow_rpow _ (by positivity), show (4:ℝ) = (2:ℝ)^2 by norm_num,
          pow_rpow _ (by positivity), ← pow_mul, mul_comm 2 n, pow_mul, mul_pow]
  apply (le_abs_self x).trans
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  calc
    _ ≤ D^(2*n) * ((2*n).factorial:ℝ)^s := h
    _ ≤ D^(2*n) * (((2:ℝ)^s)^n * (n.factorial:ℝ)^s)^2 :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by rw [mul_comm 2 n, pow_mul, mul_pow D]; ring

theorem factorial_word_bound {A B Δ : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hd : Δ < 3/4) :
    ∃ D > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ x : ℝ,
      (let k := ⌈(3:ℝ)*(2*n:ℕ)/4⌉₊
       let M := budget A B (2*n)
       x^2 ≤ (∑ i ∈ Finset.range k, M i / (i.factorial:ℝ)) +
         M k / ((k-1).factorial:ℝ) / ((k:ℝ)-Δ*(2*n:ℕ))) →
      x ≤ D^n * (n.factorial:ℝ)^(15/16:ℝ) := by
  obtain ⟨E, hE, hbound⟩ := factorial_bound hA hB hd
  refine ⟨E * (2:ℝ)^(15/16:ℝ), by positivity, ?_⟩
  intro n hn x hx
  exact word_bound_of_sq hE.le (by norm_num) (hx.trans (hbound (2*n) (by omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
