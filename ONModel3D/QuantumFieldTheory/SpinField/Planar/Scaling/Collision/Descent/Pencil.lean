module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Zero

/-! Rigidity of the one-parameter family with a root of full multiplicity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Pencil

open Polynomial

variable {d : ℕ} {P : ℕ → ℝ[X]}

theorem short_vanish (h : Pencil d P) (j k : ℕ) (hj : j < k) (hk : k ≤ d) :
    short d P j k = 0 := by
  have h0 (r : ℝ) : (translated d P r).coeff 0 = short d P 0 0 := by
    simp [h.translated_coeff r (Nat.zero_le d)]
  have h1 (r : ℝ) : (translated d P r).coeff 1 = r * short d P 1 1 := by
    rw [h.translated_coeff r h.pos, Finset.sum_range_succ, Finset.sum_range_one,
      h.short_initial (by decide) h.pos, mul_zero, zero_add, pow_one]
  have h2 : ∃ y z : ℝ, ∀ r : ℝ, (translated d P r).coeff 2 = r*y + r^2*z := by
    by_cases hl : 2 ≤ d
    · refine ⟨short d P 1 2, short d P 2 2, fun r => ?_⟩
      rw [h.translated_coeff r hl, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, h.short_initial (by decide) hl, mul_zero, zero_add, pow_one]
    · exact ⟨0, 0, fun r => by simp [h.translated_zero r (lt_of_not_ge hl)]⟩
  obtain ⟨y,z,h₂⟩ := h2
  obtain ⟨c,_,hc⟩ := bound (fun _ hr => h.translated_splits hr) h.short_head h0 h1 h₂
  refine coeff_zero (a := fun i => short d P i k) (b := short d P 0 0) (C := c) ?_ hj
  intro r hr
  rw [← h.translated_coeff r hk]
  exact hc r hr k

theorem rigidity (h : Pencil d P) {j : ℕ} (hj : j ≤ d) :
    P j = C ((P j).coeff 0) * base d ^ (d - j) :=
  h.formula h.short_vanish hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Pencil
