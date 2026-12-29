module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Dilation.Probe.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Riesz

/-! A dilated probe bound transfers back by lifting each finite
coefficient and dividing by the corresponding magnetic factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical
open scoped InnerProductSpace

theorem Reflection.bound_of_dilate {S : LatticeFamily} {Q : FieldLaw 2} {η c C₀ : ℝ}
    (hS : IsRawField S) (hg : Growth η c C₀) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C₀)
    (hQ : Q ∈ family S) (r : ℝ) (hr : 0 < r)
    (B : Reflection Q) (B' : Reflection (action (Real.log r) Q))
    {ν ν' : Probe → ℂ} {m C : ℝ} (hm : 0 < m)
    (hν : ∀ p, ν' p = ((m * factor Q r p : ℝ) : ℂ) * ν (p.dilate r hr))
    (h : Bounded B'.vector ν' C) : Bounded B.vector ν (C * m⁻¹) := by
  classical
  intro b
  choose pre hpre using Probe.surjective_dilate r hr
  let a (p : Probe) : ℂ := factor Q r (pre p)
  have ha (p : Probe) : a p ≠ 0 := Complex.ofReal_ne_zero.mpr
    (factor_pos ((hg.orbit hη hc hC hS hQ).strict.positive r hr) (pre p)).ne'
  let d : Probe →₀ ℂ := ∑ p ∈ b.support, Finsupp.single (pre p) (b p / a p)
  have hcomb {E : Type} [AddCommMonoid E] [Module ℂ E] (w : Probe → E) :
      Finsupp.linearCombination ℂ w d = ∑ p ∈ b.support, (b p / a p) • w (pre p) := by
    simp only [d, map_sum, Finsupp.linearCombination_single]
  let W (p : Probe) := (factor Q r p : ℂ) • B.vector (p.dilate r hr)
  have hgram : ∀ p q, ⟪B'.vector p, B'.vector q⟫_ℂ = ⟪W p, W q⟫_ℂ :=
    Reflection.gram_dilate hS hg hη hc hC hQ r hr B B'
  have hnorm : ‖Finsupp.linearCombination ℂ B'.vector d‖ =
      ‖Finsupp.linearCombination ℂ W d‖ := by
    have he : ⟪Finsupp.linearCombination ℂ B'.vector d,
        Finsupp.linearCombination ℂ B'.vector d⟫_ℂ =
        ⟪Finsupp.linearCombination ℂ W d, Finsupp.linearCombination ℂ W d⟫_ℂ := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hgram]
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), he]
  have hv : Finsupp.linearCombination ℂ W d = Finsupp.linearCombination ℂ B.vector b := by
    rw [hcomb W, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (b p / a p) • (a p • B.vector ((pre p).dilate r hr)) = b p • B.vector p
    rw [hpre, smul_smul, div_mul_cancel₀ _ (ha p)]
  have he : Finsupp.linearCombination ℂ ν' d = (m : ℂ) * Finsupp.linearCombination ℂ ν b := by
    rw [hcomb ν', Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hν, hpre, Complex.ofReal_mul, smul_eq_mul, smul_eq_mul]
    change (b p / a p) * ((m : ℂ) * a p * ν p) = (m : ℂ) * (b p * ν p)
    rw [mul_assoc (m : ℂ), mul_left_comm (b p / a p) (m : ℂ),
      ← mul_assoc (b p / a p), div_mul_cancel₀ _ (ha p)]
  have hd := h d
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le, hnorm, hv] at hd
  calc
    ‖Finsupp.linearCombination ℂ ν b‖ ≤ C * ‖Finsupp.linearCombination ℂ B.vector b‖ / m :=
      (le_div_iff₀ hm).2 (by rwa [mul_comm ‖Finsupp.linearCombination ℂ ν b‖])
    _ = _ := by rw [div_eq_mul_inv, mul_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
