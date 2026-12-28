module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Reduction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Entropy
import Mathlib.Tactic.Linarith

/-! Conditional Pinsker controls the extra predictive value of an
arbitrary exact record after seeing the white panel. There is no
support condition relating the panel to the exact record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open StatisticalMechanics NonGaussian MeasureTheory UniqueCFT.Entropy
open Equator.Window.Ramp
open Budget.Trial Budget.Trial.Magnetic
open Shell.Fisher (priceOf priceOf_eq priceOf_nonneg cmi_price)
open Stress.Fixed.Gap.Report (Test)
open scoped ENNReal

variable {ν : Channel.State} {X d : ℝ} {U A B : Finset Site} {D : Finset White.Tag}
    {F : Pattern 2 B → ℝ}

theorem change (ν : Channel.State) (X : ℝ) (D : Finset White.Tag) (hB : B ⊆ U \ A)
    (hf : Test F 1) (p : Sample) :
    (expect ν X U A D F p - expect ν X U ∅ D F p)^2 ≤
      2 * priceOf ν X U ∅ A B D ∅ p := by
  have hh : B ⊆ U \ (∅ ∪ A) := by simpa using hB
  have he := priceOf_eq ν X D ∅ p hh
  rw [Finset.empty_union] at he
  have hk := Stress.Fixed.Construction.Posterior.pinsker (he ▸ ENNReal.ofReal_ne_top :
    InformationTheory.klDiv (Magnetic.reading ν X U A D ∅ p B)
      (Magnetic.reading ν X U ∅ D ∅ p B) ≠ ⊤)
  rw [he, ENNReal.toReal_ofReal (priceOf_nonneg ν X D ∅ p hh)] at hk
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hf.variation.trans_eq (one_mul _)) 2).trans hk

private theorem score (hd : 0 < d) {a t r c : ℝ} (ha : |a| ≤ 1) (h : (t-r)^2 ≤ 2*c) :
    d * (2*(t*a) - a*a - r*r) ≤ 2*c + d^2 := by
  have hm : (d*a)^2 ≤ d^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2)
  linarith only [hm, h, sq_nonneg (d*a - (t-r)), mul_nonneg hd.le (sq_nonneg (a-r))]

theorem gain (hν : ResamplesWindow betaChi U ν) (ha : A ⊆ U) (hB : B ⊆ U \ A)
    (hd : ∀ j ∈ D, j.1 ∈ U) (hf : Test F 1)
    {H : Sample → ℝ} (hh : Test H 1) (ho : On A D ∅ H) (hε : 0 < d)
    (hc : cmi (White.H ν X) (truth B) (White.labels ∅ D) (truth A) ≤ d^2/8) :
    let μ := Magnetic.law ν X ∅
    let R := expect ν X U ∅ D F
    2 * (∫ p, mark F p * H p ∂μ) - (∫ p, H p * H p ∂μ) ≤ (∫ p, R p * R p ∂μ) + d := by
  intro μ R
  let T := expect ν X U A D F
  let c := priceOf ν X U ∅ A B D ∅
  have hb : B ⊆ U \ (∅ ∪ A) := by simpa using hB
  obtain ⟨hi,he⟩ := cmi_price X hν (Finset.empty_subset _) ha hb hd
    (by simp : ∀ j ∈ (∅ : Finset Tag), j.2.1 ⊆ U)
  have hk : (∫ p, c p ∂μ) ≤ d^2/8 := by
    rw [show c = priceOf ν X U ∅ A B D ∅ from rfl, he]
    simp only [Magnetic.labels, fresh, Finset.image_empty, Finset.union_empty, cmi_old]
    rwa [cmi_symm]
  have hr : Test R 1 := expect_test ν X D (by simpa using hB.trans Finset.sdiff_subset) hf
  have ht : Test T 1 := expect_test ν X D hB hf
  have h₁ := ((ht.mul hh).integrable μ).const_mul 2
  have h₂ := (hh.mul hh).integrable μ
  have h₃ := (hr.mul hr).integrable μ
  have hv := integral_mono (((h₁.sub h₂).sub h₃).const_mul (d/2))
    ((hi.const_mul 2).add (integrable_const ((d/2)^2)))
      (fun p => score (half_pos hε) (hh.2 p) (change ν X D hB hf p))
  change (∫ p, d/2 * (2*(T p * H p) - H p * H p - R p * R p) ∂μ) ≤
    ∫ p, 2*c p + (d/2)^2 ∂μ at hv
  have hu : Integrable (fun p => 2*(T p * H p) - H p * H p) μ := h₁.sub h₂
  have hy : Integrable (fun p => 2*c p) μ := hi.const_mul 2
  rw [integral_const_mul, integral_sub hu h₃, integral_sub h₁ h₂, integral_const_mul,
    integral_add hy (integrable_const _), integral_const_mul, integral_const, probReal_univ,
    one_smul] at hv
  rw [iterated hν X ha hd hB hf hh ho]
  apply le_of_mul_le_mul_left _ (half_pos hε)
  linarith only [hv,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
