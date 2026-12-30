module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Branch.Prepare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic bound for a prepared branch pays for the difference
of two successive preparations. The constants are independent of
the dimension of the matrix test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Real Mix
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P Q X F : VonNeumannAlgebra H} {Ω x y : H} {A B s : ℝ} {Y Z : H →L[ℂ] H}

/-- A branch bound for a fixed inclusion and the whole family of tests. -/
structure Branch (M : VonNeumannAlgebra H) (Ω : H) (P Q X : VonNeumannAlgebra H) (B : ℝ) : Prop where
  one : 1 ≤ B
  small : Approximable P
  large : Approximable Q
  nested : P ≤ Q
  apart : Apart Q X
  bound : ∀ Y ∈ M.commutant, ∀ k : ℝ, 1 ≤ k → ‖Y‖ ≤ exp k →
    ∀ F, Factor F → F ≤ X → gain F P Q (Y Ω) ≤ B * (k * ‖Y Ω‖^2 + ‖Y Ω‖)

theorem Branch.separate (h : Branch M Ω P Q X B) (hF : F ≤ X) : Apart F Q :=
  h.apart.symm.mono hF le_rfl

theorem scale_norm {v : ℝ} (hs : 1 ≤ s) (hv : 0 ≤ v) (hb : s^3*v ≤ 2*A) :
    s^2*v^2 ≤ 4*A^2 ∧ s^2*v ≤ 2*A := by
  have hs' := zero_le_one.trans hs
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (show 2 ≤ 3 by decide)) hv
  have h₂ : s*v ≤ 2*A :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hs (by decide : 3 ≠ 0)) hv).trans hb
  have h₃ := pow_le_pow_left₀ (mul_nonneg hs' hv) h₂ 2
  exact ⟨by linarith only [h₃],h₁.trans hb⟩

theorem Branch.scaled (h : Branch M Ω P Q X B) (ha : 1 ≤ A) (hs : 1 ≤ s)
    (hf : Factor F) (hF : F ≤ X) (hy : Y ∈ M.commutant)
    (hn : ‖Y‖ ≤ exp (17*A*s^4)) (hv : s^3*‖Y Ω‖ ≤ 2*A) :
    s^2 * gain F P Q (Y Ω) ≤ 70*(B*A^3) := by
  have ha' := zero_le_one.trans ha
  have hs' := zero_le_one.trans hs
  have hk : 1 ≤ 17*A*s^4 :=
    one_le_mul_of_one_le_of_one_le (by linarith only [ha]) (one_le_pow₀ hs)
  have hv' := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hs' _) (norm_nonneg _)) hv 2
  have hc : s^2 * (17*A*s^4 * ‖Y Ω‖^2 + ‖Y Ω‖) ≤ 70*A^3 := by
    linarith only [mul_le_mul_of_nonneg_left hv' ha',(scale_norm hs (norm_nonneg _) hv).2,
      le_self_pow₀ ha (by decide : 3 ≠ 0)]
  calc
    _ ≤ s^2 * (B * (17*A*s^4 * ‖Y Ω‖^2 + ‖Y Ω‖)) :=
      mul_le_mul_of_nonneg_left (h.bound _ hy _ hk hn _ hf hF) (sq_nonneg _)
    _ = B * (s^2 * (17*A*s^4 * ‖Y Ω‖^2 + ‖Y Ω‖)) := by ring
    _ ≤ B * (70*A^3) := mul_le_mul_of_nonneg_left hc (zero_le_one.trans h.one)
    _ = _ := by ring

theorem Branch.split [Nontrivial H] (h : Branch M Ω P Q X B) (ha : 1 ≤ A) (hs : 1 ≤ s)
    (hf : Factor F) (hF : F ≤ X) (hy : Y ∈ M.commutant)
    (hn : ‖Y‖ ≤ exp (17*A*s^4)) (hv : s^3*‖Y Ω‖ ≤ 2*A) (hx : s^3*‖x‖ ≤ 2*A) :
    s^2 * gain F P Q (x+Y Ω) ≤ 2*(s^2 * gain F P Q x) + 300*(B*A^3) := by
  have h₁ := gain_add_le hf h.small h.large h.nested (h.separate hF) x (Y Ω)
  have h₂ := h.scaled ha hs hf hF hy hn hv
  have h₃ : A^2 ≤ B*A^3 := (pow_le_pow_right₀ ha (by decide : 2 ≤ 3)).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans ha) _) h.one)
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg s),h₂,h₃,sq_nonneg A,
    (scale_norm hs (norm_nonneg _) hv).1,(scale_norm hs (norm_nonneg _) hx).1]

theorem Fit.next_norm (ha : 1 ≤ A) (hs : 1 ≤ s) (hy : Fit M Ω x A s Y)
    (hz : Fit M Ω x A (2*s) Z) : ‖Z-Y‖ ≤ exp (17*A*s^4) := by
  have ht := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hs (n := 4))
  refine (norm_sub_le _ _).trans ((add_le_add hz.norm hy.norm).trans
    ((exp_pair_le ?_).trans (exp_le_exp.mpr ?_))) <;> linarith only [ht]

theorem Fit.next_error (hs : 1 ≤ s) (hz : Fit M Ω x A (2*s) Z) :
    s^3 * ‖x-Z Ω‖ ≤ A := by
  have h := zero_le_one.trans hs
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h (show s ≤ 2*s by linarith only [h]) 3) (norm_nonneg (x-Z Ω))).trans hz.error

theorem Fit.difference (hs : 1 ≤ s) (hy : Fit M Ω x A s Y) (hz : Fit M Ω x A (2*s) Z) :
    s^3 * ‖(Z-Y) Ω‖ ≤ 2*A := by
  have he : (Z-Y) Ω = (x-Y Ω) - (x-Z Ω) := by
    rw [sub_apply]
    abel
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (pow_nonneg (zero_le_one.trans hs) 3)).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add hy.error (hz.next_error hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
