module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Decay.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Decay.Sum

/-!
# Summable differences of diagonal transfer moments

Far from the center evaluate the spectral polynomial for the fourth
difference. Reflect the negative tail and absorb the finite middle
interval using the original boundedness of the matrix elements.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

variable {f : ℤ → ℝ} {N : ℕ} {C : ℝ}

theorem moment_fourth {φ : C(UnitInterval,ℂ) →L[ℂ] ℂ}
    (h : ∀ n : ℕ, φ (monomial n) = (f ((N:ℤ)+n):ℂ)) (n : ℕ) :
    φ (fourth n) = (difference f ((N:ℤ)+n+2) : ℂ) := by
  simp only [fourth, map_add, map_sub, map_smul, smul_eq_mul, h, difference]
  push_cast
  rw [show (N:ℤ) + n + 2 + 2 = (N:ℤ) + ((n:ℤ)+4) by omega,
    show (N:ℤ) + n + 2 + 1 = (N:ℤ) + ((n:ℤ)+3) by omega,
    show (N:ℤ) + n + 2 - 1 = (N:ℤ) + ((n:ℤ)+1) by omega,
    show (N:ℤ) + n + 2 - 2 = (N:ℤ) + n by omega,
    show (N:ℤ) + n + 2 = (N:ℤ) + ((n:ℤ)+2) by omega]

theorem Moments.decay (h : Moments f N C) {i : ℤ} (hi : (N:ℤ)+2 ≤ i) :
    |difference f i| ≤ C * ((N:ℝ)+6)^4 / (1 + |(i:ℝ)|)^4 := by
  obtain ⟨φ,hφ,he⟩ := h
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = (N:ℤ)+n+2 := ⟨(i-N-2).toNat, by omega⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← moment_fourth he, mul_div_assoc]
  exact (φ.le_opNorm _).trans
    (mul_le_mul hφ (norm_fourth N n) (norm_nonneg (fourth n)) ((norm_nonneg φ).trans hφ))

theorem difference_neg (f : ℤ → ℝ) (i : ℤ) :
    difference (fun n => f (-n)) (-i) = difference f i := by
  simp only [difference]
  rw [show -(-i+2) = i-2 by omega, show -(-i+1) = i-1 by omega, neg_neg,
    show -(-i-1) = i+1 by omega, show -(-i-2) = i+2 by omega]
  ring

/-- The same positive constant works for all transverse positions
whose moments have the given start and norm bound. -/
theorem moments_decay (N : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℤ → ℝ, (∀ i, |f i| ≤ C) → Moments f N C →
      Moments (fun i => f (-i)) N C → Decay f B := by
  refine ⟨(16*C+1)*((N:ℝ)+6)^4,by positivity,?_⟩
  intro f hf hp hm i
  have hb : C * ((N:ℝ)+6)^4 ≤ (16*C+1)*((N:ℝ)+6)^4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  by_cases hi : (N:ℤ)+2 ≤ i
  · exact (hp.decay hi).trans (div_le_div_of_nonneg_right hb (by positivity))
  by_cases hj : (N:ℤ)+2 ≤ -i
  · have h := hm.decay hj
    rw [difference_neg, Int.cast_neg, abs_neg] at h
    exact h.trans (div_le_div_of_nonneg_right hb (by positivity))
  have hl : 1 + |(i:ℝ)| ≤ N+6 := by
    have h₁ : (i:ℝ) < N+2 := by exact_mod_cast lt_of_not_ge hi
    have h₂ : -(i:ℝ) < N+2 := by exact_mod_cast lt_of_not_ge hj
    have h₃ : |(i:ℝ)| ≤ N+2 := abs_le.mpr ⟨by linarith, h₁.le⟩
    linarith only [h₃]
  exact (le_div_iff₀ (by positivity)).mpr
    (mul_le_mul ((abs_difference_le hf i).trans (by linarith))
      (pow_le_pow_left₀ (by positivity) hl 4) (by positivity) (by positivity))

/-- A single majorant for all transverse Fejér sums. -/
theorem decay_mass (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ f, Decay f B → ∑' i, |difference f i| ≤ M := by
  have h : Summable (fun i : ℤ => B / (1 + |(i:ℝ)|)^4) := by
    simpa only [mul_one_div] using (decay_weight (p := 4) (by decide)).mul_left B
  refine ⟨max 1 (∑' i : ℤ, B / (1 + |(i:ℝ)|)^4), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro f hf
  exact (hf.summable.abs.tsum_le_tsum hf h).trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
