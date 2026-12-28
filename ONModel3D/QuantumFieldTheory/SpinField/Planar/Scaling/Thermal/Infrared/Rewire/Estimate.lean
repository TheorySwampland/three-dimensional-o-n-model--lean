module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire.Crossing

/-! Both heated prediction estimates use the same constant, chosen
before the inverse temperature or the radii. Only a finite four-arm
probability remains in either error term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Filter

/-- The finite-volume errors are evaluated on the fourfold cube. -/
structure Estimate (β M : ℝ) : Prop where
  first : ∀ {t s L : ℕ}, 0 < t → 8*t < s → s+1 < L →
    ∀ {X : Observable}, DependsOn X (box (t-1) : Set Site) →
    freePrediction β L X ≤ M * fullPrediction β s X +
      M * failure β t s L * freePrediction β t X
  high : ∀ {t s : ℕ}, 0 < t → 8*t+2 < s →
    ∀ {X : Observable}, DependsOn X (box (t-1) : Set Site) →
    ∀ {z b : ℝ}, 0 ≤ z → z * freePrediction β t X ≤ b →
    (∫ σ, max 0 (|z * predict β s X σ| - M*b) ∂(XY.freeState β).toMeasure) ≤
      M * b * failure β t (8*t) (s-1)

theorem estimate (h : Current.BoundedTwist) :
    ∃ M > (0 : ℝ), ∀ β, 0 ≤ β → β ≤ betaChi → Estimate β M := by
  obtain ⟨C,hC,hp⟩ := Stress.Fixed.Construction.WallGate.heatedPinning h
  obtain ⟨A,hA,ha⟩ := Delete.collar h
  let M := max (max (4*A^2*A) (C*C)) (max (C*C*(4*C^2)) (C*C*A))
  have h₁ : 4*A^2*A ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : C*C ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : C*C*(4*C^2) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : C*C*A ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, (mul_pos hC hC).trans_le h₂, fun β hβ hβ' => ?_⟩
  constructor
  · intro t s L ht hs hL X hx
    have hc := ha β hβ hβ' t L (by omega)
    have hu := Delete.first hβ hC hA (by positivity : 0 ≤ 4*A^2)
      (hp β hβ hβ' t ht) hc ht hs (by omega : s ≤ L) hx
      ((eventually_ge_atTop (4*L)).mono fun n hn => outer hβ hA.le hc (by omega) hL hn)
    refine hu.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (fullPrediction_nonneg ..)) ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h₂ (cost_unsigned hβ t (4*L) s L) (cost_nonneg ..) ((mul_pos hC hC).le.trans h₂))
      (freePrediction_nonneg ..)
  · intro t s ht hs X hx z b hz hb
    have hc := ha β hβ hβ' t (s-1) (by omega)
    have h₀ := mul_nonneg hz (freePrediction_nonneg β t X)
    have hB : C*C * (z * freePrediction β t X) * (4*C^2) ≤ M*b := by
      rw [mul_right_comm]
      exact mul_le_mul h₃ hb h₀ ((mul_pos hC hC).le.trans h₂)
    have he : ∀ᶠ n in atTop, (∫ σ, max 0 (|z * predict β s X σ| - M*b)
        ∂(XY.freeLaw β (box n)).toMeasure) ≤ M*b * failure β t (8*t) (s-1) := by
      filter_upwards [eventually_ge_atTop (4*(s-1))] with n hn
      have hn' : s ≤ n := by omega
      refine Delete.high_finite hβ hC hz (hp β hβ hβ' t ht) ht (by omega) hn' hx
        (inner hβ hC.le (hp β hβ hβ' t ht) ht hs hn') hB ?_
      refine (mul_le_mul_of_nonneg_left
        (localize hβ hA hc (by omega : 4*t ≤ 8*t) (by omega) hn)
        (mul_nonneg (mul_self_nonneg C) h₀)).trans ?_
      rw [← mul_assoc, mul_right_comm (C*C)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h₄ hb h₀ ((mul_pos hC hC).le.trans h₂))
        (failure_nonneg hβ ..)
    let F : Observable := ⟨fun σ => max 0 (|z * predict β s X σ| - M*b), continuous_const.max
      ((continuous_const.mul (predict β s X).continuous).abs.sub continuous_const)⟩
    have hu := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto _).comp
      (XY.tendsto_freeLaw hβ eventually_subset_box)
    exact le_of_tendsto hu he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire
end
