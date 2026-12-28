module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Increment

/-! Innovation in an arbitrary subset of a fixed table, preserving all old labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

def amplitude (S : K → Ω → ℝ) (mask : K → Bool) (t : ℝ) (i : K) (x : Ω) : ℝ :=
  if mask i then t * S i x else S i x

def reveal (S : K → Ω → ℝ) (mask : K → Bool) (h : ℝ) : K → Ω → ℝ :=
  amplitude S mask (Real.sqrt h)

omit [MeasurableSpace Ω] [Fintype K] in
theorem reveal_one (S : K → Ω → ℝ) (mask : K → Bool) : reveal S mask 1 = S := by
  funext i x
  simp [reveal, amplitude]

omit [MeasurableSpace Ω] [Fintype K] in
theorem reveal_zero (S : K → Ω → ℝ) (mask : K → Bool) (i : K) :
    reveal S mask 0 i = if mask i then 0 else S i := by
  funext x
  cases h : mask i <;> simp [reveal, amplitude, h]

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]

omit [MeasurableSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [Fintype K] in
theorem mask_line (hS : ∀ u, Continuous (S u)) (mask : K → Bool) :
    Line (amplitude S mask) (fun i => if mask i then S i else 0) where
  joint i := by
    by_cases h : mask i = true
    · simp only [amplitude, ite_eq_left h]
      exact continuous_fst.mul ((hS i).comp continuous_snd)
    · simp only [amplitude, ite_eq_right h]
      exact (hS i).comp continuous_snd
  velocity i := by
    split
    · exact hS i
    · exact continuous_const
  derivative t i x := by
    by_cases h : mask i = true
    · simpa [amplitude, h] using (hasDerivAt_id' t).mul_const (S i x)
    · simpa [amplitude, h] using hasDerivAt_const t (S i x)

private theorem mask_derivative (μ : ProbabilityMeasure Ω)
    (hS : ∀ u, Continuous (S u)) (hX : Continuous X) (mask : K → Bool)
    (t : ℝ) :
    HasDerivAt (fun r => risk μ (amplitude S mask r) X)
      (-(2 * (t * ∑ i, if mask i then cross μ (amplitude S mask t) X (S i) else 0))) t := by
  let W := amplitude S mask t
  let V := fun i => if mask i then S i else 0
  have hd := (mask_line hS mask).risk_derivative μ hX t
  have he (i : K) :
      (∫ p, cov μ W X (W i) p * cov μ W X (V i) p ∂μ.toMeasure.prod (Heat.noise K)) =
        t * (if mask i then cross μ W X (S i) else 0) := by
    by_cases h : mask i = true
    · have hu : W i = fun x => t * S i x := by
        funext x
        simp only [W, amplitude, ite_eq_left h]
      rw [hu]
      simp only [V, ite_eq_left h, cross, cov_const_mul_right, mul_assoc t, ← sq, integral_const_mul]
    simp only [V, ite_eq_right h, cov_zero, mul_zero, integral_zero]
  rw [Finset.mul_sum, ← Finset.sum_congr
    (show (Finset.univ : Finset K) = Finset.univ from rfl) (fun i _ => he i)]
  exact hd

theorem integral_mask (μ : ProbabilityMeasure Ω)
    (hS : ∀ u, Continuous (S u)) (hX : Continuous X) (mask : K → Bool) :
    (∫ p, (mean μ S X p - mean μ (reveal S mask 0) X p) ^ 2
      ∂μ.toMeasure.prod (Heat.noise K)) =
      ∫ k in (0 : ℝ)..1, ∑ i, if mask i then cross μ (reveal S mask k) X (S i) else 0 := by
  let T := reveal S mask
  let G := fun k => ∑ i, if mask i then cross μ (T k) X (S i) else 0
  have hL := mask_line hS mask
  have hs (k : ℝ) (i) : Continuous (T k i) := hL.at_time _ i
  have ht (i) (x) : Continuous fun k => T k i x :=
    (hL.at_state x i).comp Real.continuous_sqrt
  have hr := continuous_risk μ hs ht hX
  have hc : Continuous G := by
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases h : mask i = true
    · simp only [ite_eq_left h]
      exact continuous_cross μ hs ht hX (hS i)
    simp only [ite_eq_right h]
    exact continuous_const
  have hd (k : ℝ) (hk : 0 < k) : HasDerivAt (fun t => risk μ (T t) X) (-(G k)) k := by
    have hu := (mask_derivative μ hS hX mask (Real.sqrt k)).comp k
      (Real.hasDerivAt_sqrt hk.ne')
    have hp := Real.sqrt_pos.mpr hk
    change HasDerivAt (fun t => risk μ (T t) X)
      (-(2 * (Real.sqrt k * G k)) * (1 / (2 * Real.sqrt k))) k at hu
    convert hu using 1
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hr.continuousOn (fun k hk => hd k hk.1) (hc.neg.intervalIntegrable 0 1)
  change (∫ k in (0 : ℝ)..1, -(G k)) = risk μ (T 1) X - risk μ (T 0) X at he
  rw [intervalIntegral.integral_neg, neg_eq_iff_eq_neg, neg_sub] at he
  have hz (i) : T 0 i = T 1 i ∨ T 0 i = 0 := by
    unfold T
    rw [reveal_zero, reveal_one]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hu := gain_difference μ hs hz hX
  have h₁ : T 1 = S := reveal_one S mask
  rw [risk_eq μ (hs 0) hX, risk_eq μ (hs 1) hX] at he
  rw [h₁] at hu he
  change (∫ p, (mean μ S X p - mean μ (T 0) X p) ^ 2 ∂μ.toMeasure.prod (Heat.noise K)) =
    ∫ k in (0 : ℝ)..1, G k
  rw [← hu, he]
  ring

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
