module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Root.Position
import Mathlib.Tactic.FieldSimp

/-! A sign change gives a zero whose parameter is at least half the
two-point reading. At the leading zero the same two series bounds
measure the relative loss in terms of the fourth moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero

open Scaling FirstZero

private theorem loss_at_root {M B u : ℝ} (hlo : 1/2 ≤ B) (hhi : B ≤ 2)
    (hm : 0 ≤ M) (hu : B/2 ≤ u)
    (h₁ : 1 - B/u + M/4/(3*u^2) ≤ 0) (h₂ : 0 ≤ 1 - B/u + M/4/u^2) :
    M/48 ≤ 1 - u/B ∧ 1 - u/B ≤ 2*M := by
  have hb : 0 < B := by linarith only [hlo]
  have hp := (half_pos hb).trans_le hu
  field_simp at h₁ h₂
  have hub : u ≤ B := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,hm]
  have hl : 1/8 ≤ u*B := by
    have hq : 1/4 ≤ u := by linarith only [hu,hlo]
    exact le_trans (by norm_num : (1:ℝ)/8 ≤ 1/4 * (1/2))
      (mul_le_mul hq hlo (by norm_num) hp.le)
  have hh : u*B ≤ 4 := by
    exact (mul_le_mul (hub.trans hhi) hhi hb.le (by norm_num)).trans (by norm_num)
  rw [one_sub_div hb.ne', le_div_iff₀ hb, div_le_iff₀ hb]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,mul_le_mul_of_nonneg_left hh hm]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h₂,mul_le_mul_of_nonneg_left hl hm]

private theorem left_sign {M B : ℝ} (hlo : 1/2 ≤ B) (hsmall : M ≤ 1/8) :
    1 - B/(B/2) + M/4/(B/2)^2 ≤ 0 := by
  have hb : 0 < B := by linarith only [hlo]
  field_simp
  nlinarith only [hsmall,hlo]

theorem leading_loss {μ : FieldLaw 2} {A : Source} (hm : RegularLaw μ) (ha : Valid A)
    {B M : ℝ} (hlo : 1/2 ≤ B) (hhi : B ≤ 2) (hM : 0 ≤ M) (hsmall : M ≤ 1/8)
    (he : ∀ u : ℝ, B/2 ≤ u → ∃ s : ℝ, sourceValue μ A u = (s : ℂ) ∧
      1 - B/u + M/4/(3*u^2) ≤ s ∧ s ≤ 1 - B/u + M/4/u^2) :
    M/48 ≤ 1 - first μ A / B ∧ 1 - first μ A / B ≤ 2*M := by
  have hb : 0 < B := by linarith only [hlo]
  have hc := continuous_generator hm ha
  have h0 : generator μ A 0 ≠ 0 := by simp
  have hf : ContinuousOn (fun u => (sourceValue μ A u).re) (Set.Icc (B/2) B) := by
    intro u hu
    have hp := (half_pos hb).trans_le hu.1
    have ht : ContinuousAt (fun v : ℝ => Complex.I / (Real.sqrt v : ℂ)) u :=
      continuousAt_const.div (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp))
    exact ((Complex.continuous_re.comp hc).continuousAt.comp ht).continuousWithinAt
  have hl : (sourceValue μ A (B/2)).re ≤ 0 := by
    obtain ⟨s,hs,_,hh⟩ := he (B/2) le_rfl
    rw [hs,Complex.ofReal_re]
    exact hh.trans (left_sign hlo hsmall)
  have hh : 0 ≤ (sourceValue μ A B).re := by
    obtain ⟨s,hs,hl',_⟩ := he B (half_le_self hb.le)
    rw [hs,Complex.ofReal_re]
    rw [div_self hb.ne',sub_self,zero_add] at hl'
    exact le_trans (by positivity) hl'
  obtain ⟨u,hu,hz⟩ := intermediate_value_Icc (half_le_self hb.le) hf
    (show (0 : ℝ) ∈ Set.Icc (sourceValue μ A (B/2)).re (sourceValue μ A B).re from ⟨hl,hh⟩)
  obtain ⟨s,hs,_⟩ := he u hu.1
  have hroot : sourceValue μ A u = 0 := by
    change (sourceValue μ A u).re = 0 at hz
    rw [hs,Complex.ofReal_re] at hz
    rw [hs,hz,Complex.ofReal_zero]
  have hu' : B/2 ≤ first μ A :=
    hu.1.trans (le_leading hc.continuousAt h0 ((half_pos hb).trans_le hu.1) hroot)
  have hz' : sourceValue μ A (first μ A) = 0 :=
    leading_attained hc h0 ((half_pos hb).trans_le hu')
  obtain ⟨v,hv,h₁,h₂⟩ := he _ hu'
  obtain rfl : v = 0 := Complex.ofReal_eq_zero.mp (hv.symm.trans hz')
  exact loss_at_root hlo hhi hM hu' h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero
