module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.MeanBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.MomentMean

/-! The spherical mean of a homogeneous kernel is bounded below by its axial
value, summable/laplacian.md. Finitely many reflected sources give the bound,
so the spectral law is not used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum (Law)

variable {φ : ℝ → ℝ} {a b : ℝ}

theorem weight_continuous (hφ : Continuous φ) (ha : 0 < a)
    (hs : ∀ s, φ s ≠ 0 → a ≤ s ∧ s ≤ b) (k : ℕ) : Continuous fun s => φ s / √s^k := by
  have he : (fun s => φ s / √s^k) = fun s => φ s / √(max s a)^k := by
    ext s
    by_cases h : φ s = 0
    · simp [h]
    · rw [max_eq_left (hs s h).1]
  rw [he]
  refine hφ.div (by fun_prop) fun s => ?_
  exact pow_ne_zero k (Real.sqrt_pos.mpr (ha.trans_le (le_max_right s a))).ne'

theorem weight_compact (hs : ∀ s, φ s ≠ 0 → a ≤ s ∧ s ≤ b) (k : ℕ) :
    HasCompactSupport fun s => φ s / √s^k :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) fun s hx =>
    hs s fun h => hx (by simp [h])

theorem weight_shift (ha : 0 < a) (hs : ∀ s, φ s ≠ 0 → a ≤ s ∧ s ≤ b) (k n : ℕ) (s : ℝ) :
    s^n * (φ s / √s^(k+2*n)) = φ s / √s^k := by
  by_cases h : φ s = 0
  · simp [h]
  have hp : 0 < s := ha.trans_le (hs s h).1
  have hr : 0 < √s := Real.sqrt_pos.mpr hp
  rw [pow_add,pow_mul,Real.sq_sqrt hp.le]
  field_simp

theorem rigid_of_modes (hm : ∀ B, Homogeneous B → Modes B) : Rigid := by
  intro B hB φ hφ h0 a b ha hs
  obtain ⟨c0,c1,c2,hf⟩ := hB.form (hm B hB)
  have hc := weight_continuous hφ ha hs
  have hk := weight_compact hs
  have hax : B ![1,0,0] = c0 := by
    have he : ∑ i, (![1,0,0] : Point 2) i^2 = 1 := by simp [Fin.sum_univ_three]
    rw [hf _ (by rw [he]; exact one_pos),he]
    simp [pairs,triple]
  have h5 : Integrable fun x : Point 2 => φ (∑ i, x i^2) / √(∑ i, x i^2)^5 := by
    simpa only [pow_zero,one_mul] using radial_integrable (hc 5) (hk 5) 0 0 0
  have h9 := pairs_integrable (hc 9) (hk 9)
  have h11 := triple_integrable (hc 11) (hk 11)
  have hi : ∫ x : Point 2, B x * φ (∑ i, x i^2) =
      (c0 + c1/5 + c2/105) * ∫ x : Point 2, φ (∑ i, x i^2) / √(∑ i, x i^2)^5 := by
    have he : ∫ x : Point 2, B x * φ (∑ i, x i^2) = ∫ x : Point 2,
        (c0 * (φ (∑ i, x i^2) / √(∑ i, x i^2)^5) +
          c1 * (pairs x * (φ (∑ i, x i^2) / √(∑ i, x i^2)^9)) +
          c2 * (triple x * (φ (∑ i, x i^2) / √(∑ i, x i^2)^11))) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases h : φ (∑ i, x i^2) = 0
      · simp only [h,mul_zero,zero_div,add_zero]
      · simp only
        rw [hf x (ha.trans_le (hs _ h).1)]
        ring
    rw [he,integral_add ((h5.const_mul _).fun_add (h9.const_mul _)) (h11.const_mul _),
      integral_add (h5.const_mul _) (h9.const_mul _),integral_const_mul,integral_const_mul,
      integral_const_mul,pairs_mean (hc 9) (hk 9),triple_mean (hc 11) (hk 11)]
    simp only [weight_shift ha hs 5 2,weight_shift ha hs 5 3]
    ring
  rw [hi,hax]
  exact mul_le_mul_of_nonneg_right (hB.mean hf)
    (integral_nonneg fun x => div_nonneg (h0 _) (by positivity))

/-- The form with the spectral law among the hypotheses. -/
theorem rigid_of (_ : ∀ B, Homogeneous B → ∃ σ, Law B σ)
    (hm : ∀ B, Homogeneous B → Modes B) : Rigid :=
  rigid_of_modes hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
