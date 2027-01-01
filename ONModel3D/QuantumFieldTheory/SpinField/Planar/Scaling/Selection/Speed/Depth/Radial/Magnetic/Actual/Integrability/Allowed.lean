module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Fine
import Mathlib.Tactic.Positivity

/-! Work with normalized tests rather than a chosen truncation
level, so that the substitution estimate can be applied once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset Filter Reference
open Reverse (normAt normAt_nonneg normAt_mono lift)
open Update.Dual (Priced)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N M s k l d u t n j : ℕ} {B C D L a : ℝ}
    {q z : Letters A} {F G : Reverse.Row A s}

def Allowed (q : Letters A) (t u : ℕ) (f : Reverse.Test A N) : Prop :=
  ∃ a ∈ Set.Ioc (0:ℝ) 1, (∀ x, |f x| ≤ (a^t)⁻¹) ∧ normAt q 1 f ≤ a^(t+u)*(a^t)⁻¹

theorem Allowed.zero (q : Letters A) (t u N : ℕ) : Allowed q t u (0 : Reverse.Test A N) := by
  refine ⟨1,⟨one_pos,le_rfl⟩,fun _ => by simp,?_⟩
  rw [one_pow,one_pow,inv_one,one_mul]
  exact Reverse.normAt_bound _ _ zero_le_one fun _ => by simp

theorem Allowed.bound {f : Reverse.Test A N} (h : Allowed q t l f)
    (hF : Fine q k d t l C F) (hN : N ≤ s) : |F (lift hN f)| ≤ C*(1+(N:ℝ))^d := by
  obtain ⟨a,ha,hf,hh⟩ := h
  have hp := pow_pos ha.1 t
  have ht := hF N hN f a ha _ (inv_pos.mpr hp).le
    (Reverse.normAt_bound _ _ (inv_pos.mpr hp).le hf) hh
  rwa [mul_inv_cancel₀ hp.ne',mul_one] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
