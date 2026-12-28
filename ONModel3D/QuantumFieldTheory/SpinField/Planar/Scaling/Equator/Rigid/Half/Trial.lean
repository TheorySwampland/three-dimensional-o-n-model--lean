module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A vector trial at a finite tip. The two error allowances are
quadratic at the center and constant on the opposite edge. The
norm, leading energy, and derivative can all depend on the tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Complex Filter Set Strip Projection.Axis
open scoped Real InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The derivative is measured relative to the leading translation
energy L. N is the positive norm used for the relative deviation. -/
def Trial (A : ClosedSubmodule ℝ H) (ξ : H) (N L D ε : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ (X : ℂ → H) (V : H), X 0 = ξ ∧ Endpoint A (X 0) ∧ Bounded X ∧
    (∀ t : ℝ, X t ∈ A) ∧ HasDerivAt (fun t : ℝ => X t) V 0 ∧
    L + N * (D - ε) ≤ (⟪X 0, V⟫_ℂ).im ∧
    (∀ t : ℝ, ‖X t‖ ^ 2 ≤ ‖X 0‖ ^ 2 + N * (f (base t) + ε * base t ^ 2)) ∧
    ∀ t : ℝ, ‖X (t + π * I)‖ ^ 2 ≤ ‖X 0‖ ^ 2 + N * (g (ratio t) + ε)

variable {A : ClosedSubmodule ℝ H} {ξ : H} {N L D ε : ℝ} {f g : ℝ → ℝ}

theorem Trial.lower (h : Trial A ξ N L D ε f g) (hn : 0 < N) (he : Excess f g) :
    D - ε - (totalCost f g + ε * allowance) / (2 * π) ≤ (form A ξ - L) / N := by
  obtain ⟨X, V, h₀, ha, hb, hx, hd, ht, hl, hu⟩ := h
  have hh := (he.adjust N ε).lower ha hb hx hd hl hu
  rw [he.adjust_cost, h₀] at hh
  rw [h₀] at ht
  apply (le_div_iff₀ hn).mpr
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh, ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
end
