module

public import ONModel3D.StatisticalMechanics.Directional.Range
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

/-! Change of a test in the unit interval under a normalized density tilt,
ising-ii/random.md, lines 93–105. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory

private theorem upper {r f : ℝ} (hf : f ∈ Set.Icc (0:ℝ) 1) :
    r * f - f ≤ max (r-1) 0 := by
  rw [← sub_one_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.1).trans
    (mul_le_of_le_one_right (le_max_right _ _) hf.2)

theorem tilt_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {r f : X → ℝ} {a b c : ℝ} (hr : Measurable r) (hf : Measurable f)
    (hrange : ∀ᵐ x ∂μ, r x ∈ Set.Icc a b) (htest : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0:ℝ) 1)
    (hnorm : (∫ x, r x ∂μ) = 1) (ha : 0 < a) (hc : 0 ≤ c) (hratio : b ≤ a * Real.exp (4*c)) :
    |(∫ x, r x * f x ∂μ) - ∫ x, f x ∂μ| ≤ Real.tanh c := by
  have hi : Integrable r μ := Integrable.of_bound hr.aestronglyMeasurable b <|
    hrange.mono fun _ h => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha.le.trans h.1)]
      exact h.2
  have ha1 : a ≤ 1 := by
    simpa only [integral_const, probReal_univ, one_smul, hnorm] using
      integral_mono_ae (integrable_const a) hi (hrange.mono fun _ h => h.1)
  have hb1 : 1 ≤ b := by
    simpa only [integral_const, probReal_univ, one_smul, hnorm] using
      integral_mono_ae hi (integrable_const b) (hrange.mono fun _ h => h.2)
  refine le_trans ?_ (range_le_tanh ha ha1 hb1 hc hratio)
  rcases (ha1.trans hb1).eq_or_lt with hab | hab
  · have he : (fun x => r x * f x) =ᵐ[μ] f := by
      filter_upwards [hrange] with x hx
      rw [show r x = 1 by linarith only [hx.1, hx.2, ha1, hb1, hab], one_mul]
    rw [integral_congr_ae he, sub_self, abs_zero, hab, sub_self, div_zero]
  have hfn : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 := htest.mono fun _ h => by
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hfi := Integrable.of_bound hf.aestronglyMeasurable 1 hfn
  have hri := hi.mul_bdd hf.aestronglyMeasurable hfn
  have hu {g : X → ℝ} (hg : Integrable g μ)
      (h : ∀ᵐ x ∂μ, g x ≤ max (r x - 1) 0) :
      (∫ x, g x ∂μ) ≤ (b-1)*(1-a)/(b-a) := by
    have hm : Integrable (fun x => (b-1)*(r x-a)/(b-a)) μ :=
      ((hi.sub (integrable_const a)).const_mul _).div_const _
    refine (integral_mono_ae hg hm ?_).trans_eq ?_
    · filter_upwards [hrange, h] with x hx hx'
      exact hx'.trans (positive_part_le ha1 hb1 hab hx)
    · rw [integral_div, integral_const_mul, integral_sub hi (integrable_const _),
        integral_const, probReal_univ, one_smul, hnorm]
  rw [← integral_sub hri hfi]
  apply abs_le.mpr
  constructor
  · have h₁ : Integrable (fun x => r x - 1) μ := hi.sub (integrable_const _)
    have h₂ : Integrable (fun x => r x * f x - f x) μ := hri.sub hfi
    have h := hu (g := fun x => (r x - 1) - (r x * f x - f x)) (h₁.sub h₂) <| by
      filter_upwards [htest] with x hx
      have h := upper (r := r x) (f := 1 - f x)
        ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
      linarith only [h]
    rw [integral_sub h₁ h₂, integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul, hnorm, sub_self, zero_sub] at h
    exact neg_le.mp h
  · exact hu (hri.sub hfi) (htest.mono fun _ hx => upper hx)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
