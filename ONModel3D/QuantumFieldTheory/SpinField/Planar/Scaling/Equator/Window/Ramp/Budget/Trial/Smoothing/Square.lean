module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Round
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the quadratic ratio at the center from an averaged moment
of exponent strictly above two and an arbitrary-order smoothing
error. The integer scale is fixed before choosing any observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open MeasureTheory

theorem square {β : ℝ} (hb : 2 < β) (hβ : β < 3) {p : ℕ} (hp : 1 ≤ p)
    (k : ℕ := 2) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ C : ℝ, 1 ≤ C → ∃ D : ℝ, 1 ≤ D ∧
    ∀ r d : ℕ, 1 ≤ r → 128*r ≤ d → (d:ℝ) ≤ D*r ∨
      ∃ s : ℕ, 1 ≤ s ∧ k*b*s ≤ d ∧
      ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
        [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
        (Y S Z : X → ℝ), Continuous Y → Continuous S → Continuous Z →
        (∀ x, 0 ≤ Y x) → (∀ x, 0 ≤ S x) → (∀ x, 0 ≤ Z x) →
        (∀ x, Y x ≤ C*(S x + Z x)) → (∀ x, Z x ≤ C) →
        (∫ x, Z x ∂μ) ≤ C * ((s:ℝ)/d)^b →
        (∫ x, S x ^ p ∂μ) ≤ (C * ((r:ℝ)/s)^β)^p →
        (∫ x, Y x ^ p ∂μ) ≤ (D * ((r:ℝ)/d)^2)^p := by
  obtain ⟨b,hb',ho⟩ := Round.order hb p
  obtain ⟨M,hm,ht⟩ := Round.threshold hb b k
  refine ⟨b,hb',fun C hc => ⟨max M (32*C^2),hm.trans (le_max_left ..),?_⟩⟩

  intro r d hr hd
  have hr' : 0 < (r:ℝ) := by positivity
  rcases le_total ((d:ℝ)/r) M with h|h
  · exact Or.inl ((div_le_iff₀ hr').mp (h.trans (le_max_left ..)))
  obtain ⟨s,hs,hs',hl,hu⟩ := Round.choose hb hr (by omega : r ≤ d) ho (ht _ h)
  refine Or.inr ⟨s,hs,hs',?_⟩
  intro X _ _ _ _ μ _ Y S Z hy hs₁ hz hy' hs₁' hz' hc' hu' he hm'
  let T := ((r:ℝ)/d)^2
  have hT : 0 ≤ T := sq_nonneg _
  have hx : (2:ℝ)^β ≤ 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two hβ.le).trans_eq ?_
    norm_num
  have h₁ : (∫ x, S x ^ p ∂μ) ≤ (C * (8*T))^p :=
    hm'.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left
        (hl.trans (mul_le_mul_of_nonneg_right hx hT)) (by positivity)) _)
  have h₂ : (∫ x, Z x ∂μ) ≤ C * (8*T)^p :=
    he.trans (mul_le_mul_of_nonneg_left
      (hu.trans (pow_le_pow_left₀ hT (le_mul_of_one_le_left hT (by norm_num)) _))
      (by positivity))

  refine (Round.joint hp (zero_le_one.trans hc) (by positivity)
    hy hs₁ hz hy' hs₁' hz' hc' hu' h₁ h₂).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [show 4*C^2*(8*T) = 32*C^2*T by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hT

theorem square_inner {β : ℝ} (hb : 2 < β) (hβ : β < 3) {p : ℕ} (hp : 1 ≤ p) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ C : ℝ, 1 ≤ C → ∃ D : ℝ, 1 ≤ D ∧
    ∀ r d : ℕ, 1 ≤ r → 128*r ≤ d → (d:ℝ) ≤ D*r ∨
      ∃ s : ℕ, 1 ≤ s ∧ 64*b*s ≤ d ∧
      ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
        [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
        (Y S Z : X → ℝ), Continuous Y → Continuous S → Continuous Z →
        (∀ x, 0 ≤ Y x) → (∀ x, 0 ≤ S x) → (∀ x, 0 ≤ Z x) →
        (∀ x, Y x ≤ C*(S x + Z x)) → (∀ x, Z x ≤ C) →
        (∫ x, Z x ∂μ) ≤ C * ((s:ℝ)/d)^b →
        (∫ x, S x ^ p ∂μ) ≤ (C * ((r:ℝ)/s)^β)^p →
        (∫ x, Y x ^ p ∂μ) ≤ (D * ((r:ℝ)/d)^2)^p :=
  square hb hβ hp 64

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
