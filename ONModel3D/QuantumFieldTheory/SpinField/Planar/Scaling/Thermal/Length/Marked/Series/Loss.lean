module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge

/-! The two charge-qualified records in the temperature band share
a single constant. The required drop may be chosen after this constant,
and the delay at distance d can be arbitrarily large as a function of d. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open NonGaussian

variable {α δ ρ C A : ℝ}

theorem find (ht : Current.BoundedTwist) (hα : 0 < α) (hδ : α < δ)
    (hA : 0 < A) (hρ : 3/2 < ρ) (hr : ρ < 3) (hC : 1 ≤ C)
    (D : ℝ) (L : ℕ → ℕ) :
    ∃ N : ℕ, ∀ (β : Band) (n : ℕ), N ≤ n → (2:ℝ)^n * m β ≤ D →
      Charge.Regular (X β) (1+δ) A (2^n) →
      ∃ i j, margin L N n i j ∧ root β α i ∧ root β α j ∧ ¬ Wide α ρ C β i j :=
  find_of_reflected ht hα hδ hA (reflected hα hρ hr hC) D L

theorem loss (ht : Current.BoundedTwist) (hα : 0 < α) (hα' : α < 1)
    (hρ : 3-α < ρ) (hr : ρ < 3) :
    ∃ F ≥ (1:ℝ), ∀ ξ > (0:ℝ), ∀ δ > α, ∀ A > (0:ℝ), ∀ (D : ℝ) (L : ℕ → ℕ),
      ∃ N : ℕ, ∀ (β : Band) (n : ℕ), N ≤ n → (2:ℝ)^n * m β ≤ D →
        Charge.Regular (X β) (1+δ) A (2^n) →
        ∃ i j, margin L N n i j ∧ Chosen β α ρ F ξ i j := by
  obtain ⟨F,hF,h⟩ := Transfer.uniform hα hα' hρ hr
    (show 0 < (2:ℝ)^(1+α) by positivity)
  have hq : qualifies α ρ F :=
    qualifies_of_regular hα (Filter.Eventually.of_forall fun i β => h β i)
  refine ⟨F,hF,fun ξ hξ δ hδ A hA D L => choose ht hα hδ hA hξ hq ?_ D L⟩
  exact reflected hα (by linarith only [hα',hρ]) hr (one_le_cost α ξ hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
