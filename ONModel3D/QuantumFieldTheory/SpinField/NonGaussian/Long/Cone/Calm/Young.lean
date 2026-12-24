module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Final

/-! A product of a function of the final radii with a small factor. The small
factor enters with a high power, and the other factor with its square and its
mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

theorem power_step {x θ : ℝ≥0∞} (hθ : θ ≠ 0) (hθ' : θ ≠ ⊤) (hx : θ < x) (k : ℕ) :
    x * x / θ ≤ (θ^(k+1))⁻¹ * x^(k+2) := by
  have hθk : θ^k ≠ 0 := pow_ne_zero _ hθ
  have hθk' : θ^k ≠ ⊤ := ENNReal.pow_ne_top hθ'
  have h1 : 1 ≤ x^k * (θ^k)⁻¹ := by
    rw [← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (.inl hθk) (.inl hθk'),one_mul]
    exact pow_le_pow_left₀ zero_le hx.le k
  calc x * x / θ = x * x * θ⁻¹ * 1 := by rw [ENNReal.div_eq_inv_mul,mul_one,mul_comm]
    _ ≤ x * x * θ⁻¹ * (x^k * (θ^k)⁻¹) := mul_le_mul' le_rfl h1
    _ = (θ^(k+1))⁻¹ * x^(k+2) := by
      rw [pow_succ θ k,ENNReal.mul_inv (.inl hθk) (.inl hθk')]
      ring

/-- The product of two numbers, with a high power of the first. -/
theorem three_terms {x y θ : ℝ≥0∞} (hθ : θ ≠ 0) (hθ' : θ ≠ ⊤) {p : ℕ} (hp : 2 ≤ p) :
    x * y ≤ θ * (y * y) + θ * 1 + (θ^(p-1))⁻¹ * x^p := by
  rw [mul_one]
  rcases le_or_gt x (θ * y) with h | h
  · have h₀ : x * y ≤ θ * (y * y) :=
      calc x * y ≤ θ * y * y := mul_le_mul' h le_rfl
        _ = θ * (y * y) := mul_assoc ..
    exact le_add_right (le_add_right h₀)
  · have hy : y ≤ x / θ := by
      rw [ENNReal.le_div_iff_mul_le (.inl hθ) (.inl hθ'),mul_comm]
      exact h.le
    have h₁ : x * y ≤ x * x / θ := by
      rw [mul_div_assoc]; exact mul_le_mul' le_rfl hy
    have h₂ : x * x / θ ≤ θ + (θ^(p-1))⁻¹ * x^p := by
      rcases le_or_gt x θ with hx | hx
      · have h₃ : x * x / θ ≤ θ :=
          calc x * x / θ ≤ θ * θ / θ := ENNReal.div_le_div_right (mul_le_mul' hx hx) _
            _ = θ := ENNReal.mul_div_cancel_right hθ hθ'
        exact le_add_right h₃
      · obtain ⟨k,rfl⟩ : ∃ k, p = k + 2 := ⟨p-2,by omega⟩
        rw [show k + 2 - 1 = k + 1 by omega]
        exact le_add_left (power_step hθ hθ' hx k)
    calc x * y ≤ x * x / θ := h₁
      _ ≤ θ + (θ^(p-1))⁻¹ * x^p := h₂
      _ ≤ θ * (y * y) + θ + (θ^(p-1))⁻¹ * x^p := by rw [add_assoc]; exact le_add_left le_rfl

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q : I → ℝ} {σ τ : I → ℝ≥0∞}

/-- A function of the final radii with a small factor of high moment. -/
theorem final_small {Y X : Reading I} (hY : Measurable Y) (hX : Measurable X) {θ : ℝ≥0∞}
    (hθ : θ ≠ 0) (hθ' : θ ≠ ⊤) {p : ℕ} (hp : 2 ≤ p) :
    final g σ [] τ (fun s => X s * Y s) q ≤ θ * final g σ [] τ (fun s => Y s * Y s) q +
      θ * final g σ [] τ (fun _ => 1) q + (θ^(p-1))⁻¹ * final g σ [] τ (fun s => X s ^ p) q := by
  rw [final_law g (X := fun s => X s * Y s) (hX.mul hY),
    final_law g (X := fun s => Y s * Y s) (hY.mul hY),
    final_law g (X := fun _ => 1) measurable_const,
    final_law g (X := fun s => X s ^ p) (hX.pow_const p)]
  have hYY : Measurable fun t : History I => Y (t 0) * Y (t 0) :=
    (hY.mul hY).comp (measurable_pi_apply 0)
  have hXp : Measurable fun t : History I => X (t 0) ^ p :=
    (hX.pow_const p).comp (measurable_pi_apply 0)
  have key (a b : I) : σ a * (τ b * ∫⁻ t, X (t 0) * Y (t 0) ∂Marked.law g q a b) ≤
      θ * (σ a * (τ b * ∫⁻ t, Y (t 0) * Y (t 0) ∂Marked.law g q a b)) +
        θ * (σ a * (τ b * ∫⁻ _t, 1 ∂Marked.law g q a b)) +
          (θ^(p-1))⁻¹ * (σ a * (τ b * ∫⁻ t, X (t 0) ^ p ∂Marked.law g q a b)) := by
    have hint : ∫⁻ t, X (t 0) * Y (t 0) ∂Marked.law g q a b ≤
        θ * ∫⁻ t, Y (t 0) * Y (t 0) ∂Marked.law g q a b + θ * ∫⁻ _t, 1 ∂Marked.law g q a b +
          (θ^(p-1))⁻¹ * ∫⁻ t, X (t 0) ^ p ∂Marked.law g q a b := by
      rw [← lintegral_const_mul _ hYY,← lintegral_const_mul _ measurable_const,
        ← lintegral_const_mul _ hXp,← lintegral_add_left (hYY.const_mul _),
        ← lintegral_add_left (f := fun t : History I => θ * (Y (t 0) * Y (t 0)) + θ * 1)
          ((hYY.const_mul _).add (measurable_const.const_mul _))]
      exact lintegral_mono fun t => three_terms hθ hθ' hp
    calc _ ≤ σ a * (τ b * (θ * ∫⁻ t, Y (t 0) * Y (t 0) ∂Marked.law g q a b +
          θ * ∫⁻ _t, 1 ∂Marked.law g q a b + (θ^(p-1))⁻¹ * ∫⁻ t, X (t 0) ^ p ∂Marked.law g q a b)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hint)
      _ = _ := by ring
  calc _ = ∑ a, ∑ b, σ a * (τ b * ∫⁻ t, X (t 0) * Y (t 0) ∂Marked.law g q a b) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ a, ∑ b, (θ * (σ a * (τ b * ∫⁻ t, Y (t 0) * Y (t 0) ∂Marked.law g q a b)) +
        θ * (σ a * (τ b * ∫⁻ _t, 1 ∂Marked.law g q a b)) +
          (θ^(p-1))⁻¹ * (σ a * (τ b * ∫⁻ t, X (t 0) ^ p ∂Marked.law g q a b))) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b
    _ = _ := by simp only [Finset.mul_sum,Finset.sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
