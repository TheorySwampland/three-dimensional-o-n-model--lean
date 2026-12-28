module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Slope
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Choosing the power of the magnetic order -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

def exponent (K : ℕ) : ℝ := 1/(2*((K:ℝ)+1))

theorem exponent_pos (K : ℕ) : 0 < exponent K := by
  unfold exponent
  positivity

theorem exponent_lt_one (K : ℕ) : exponent K < 1 := by
  rw [exponent, div_lt_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) K]

theorem shift_small {C N : ℝ} (hc : 0 ≤ C) (h₁ : 1 ≤ N) (h₂ : 4*C ≤ N) :
    C*N^2*(N^2+1) ≤ N^8/2 := by
  have h₃ : N^5 ≤ N^8 := pow_le_pow_right₀ h₁ (by decide)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ N^4 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h₁) (mul_nonneg hc (sq_nonneg N))
  linarith only [h₃,h₄,h₅]

private theorem dyadic_order {j : ℕ} (hj : 1 ≤ j) :
    ∃ l : ℕ, 8*(j:ℝ) ≤ (2:ℝ)^l ∧ (2:ℝ)^l ≤ 16*(j:ℝ) := by
  refine ⟨Nat.log 2 j + 4, ?_, ?_⟩
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
    rw [pow_succ] at h
    have h' : 8*j ≤ (2:ℕ)^(Nat.log 2 j+4) := by
      rw [pow_add]
      norm_num
      omega
    exact_mod_cast h'
  · have h := Nat.pow_log_le_self 2 (show j ≠ 0 by omega)
    have h' : (2:ℕ)^(Nat.log 2 j+4) ≤ 16*j := by
      rw [pow_add]
      norm_num
      omega
    exact_mod_cast h'

theorem iteration_count {K j : ℕ} {N : ℝ} (hk : 2 ≤ (1+rise)^K)
    (hp : 0 < N) (hN : 16 ≤ N^(exponent K)) (hj : 1 ≤ j) (h : (j:ℝ) ≤ N^(exponent K)) :
    ∃ n : ℕ, (2:ℝ)^n * j ≤ N ∧ 8*(j:ℝ) ≤ (1+rise)^n := by
  obtain ⟨l,hl,hu⟩ := dyadic_order hj
  have ht := hu.trans (mul_le_mul hN h (Nat.cast_nonneg _) (by positivity))
  refine ⟨K*l, ?_, ?_⟩
  · have he : (exponent K + exponent K) * ((↑(K+1) : ℝ)) = 1 := by
      unfold exponent
      push_cast
      field_simp
      ring
    calc
      (2:ℝ)^(K*l)*j = ((2:ℝ)^l)^K*j := by rw [mul_comm K l, pow_mul]
      _ ≤ ((2:ℝ)^l)^(K+1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith only [hl,Nat.cast_nonneg (α:=ℝ) j])
          (by positivity)
      _ ≤ (N^(exponent K) * N^(exponent K))^(K+1) :=
        pow_le_pow_left₀ (by positivity) ht _
      _ = N := by
        rw [← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le, he, Real.rpow_one]
  · rw [pow_mul]
    exact hl.trans (pow_le_pow_left₀ (by norm_num) hk _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
