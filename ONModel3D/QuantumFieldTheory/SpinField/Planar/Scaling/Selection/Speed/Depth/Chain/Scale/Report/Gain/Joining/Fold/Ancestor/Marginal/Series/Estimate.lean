module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Scale
import Mathlib.Tactic.Positivity

/-! One scalar price covers all inverse and direct bounds, while a factored exponential is retained for the marginal discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series

open Finset
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {m k N a b : ℕ} {D L c ε : ℝ}

open Meet.Green (discount discount_pos discount_one)

theorem estimate {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m k : ℕ) (hL : 0 < L) :
    ∃ a : ℕ, ∃ B > (0:ℝ), ∀ γ > (0:ℝ), ∀ D ≥ (1:ℝ), ∀ z : ℤ, ∀ R N : ℕ,
      let A := D*discount (scale γ a) z
      let T := D*exp (-(α*R))
      let C := allowance B D a*(1+(N:ℝ))^a*discount γ z
      Sheet.budget k (combine N m) A ≤ C ∧
      Correction.error k N β L A T ≤ C*(exp (-(min α β*R)) + exp (-(min α β*N))) := by
  obtain ⟨a,B,hB,h⟩ := Price.polynomial m k hL hβ
  refine ⟨a,B,hB,?_⟩
  intro γ hγ D hD z R N A T C
  have hD' := zero_lt_one.trans_le hD
  have h₀ : D ≤ A := le_mul_of_one_le_right hD'.le (discount_one (scale_pos hγ _).le _)
  have h₁ : T ≤ A := (mul_le_of_le_one_right hD'.le (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))).trans h₀
  obtain ⟨hb,he⟩ := h N A (hD.trans h₀)
  have h₂ : B*(1+(N:ℝ))^a*A^a*D ≤ C := pay hD hB hγ z N a
  have hA := hD'.trans_le h₀
  refine ⟨hb.trans ((le_mul_of_one_le_right (by positivity) hD).trans h₂),?_⟩
  refine (he T (by unfold T;positivity) h₁).trans ?_
  have ht := shrink hD (min_le_left α β) (min_le_right α β) R N
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ B*(1+(N:ℝ))^a*A^a)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series
end
