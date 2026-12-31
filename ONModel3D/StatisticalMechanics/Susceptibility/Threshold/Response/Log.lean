module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Logarithmic form of a one-sided integral estimate. The mean need
only be monotone. We differentiate a primitive of the retained response,
so no interchange of differentiation and thermodynamic limit is needed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open MeasureTheory Set

variable {f g : ℝ → ℝ} {a b : ℝ}

/-- The retained derivative may account for just a part of the increase of the mean. -/
theorem integral_div_le_log (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) (hp : 0 < f a)
    (hi : IntervalIntegrable g volume a b) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hle : ∀ x ∈ Icc a b, (∫ t in a..x, g t) ≤ f x - f a) :
    IntegrableOn (fun x => g x / f x) (Ioc a b) ∧
      (∫ x in Ioc a b, g x / f x) ≤ Real.log (f b / f a) := by
  let F (x : ℝ) := f a + ∫ t in a..x, g t
  have hF : MonotoneOn F (Icc a b) := by
    intro x hx y hy hxy
    apply add_le_add_right
    apply intervalIntegral.integral_mono_interval le_rfl hx.1 hxy
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
        hg t ⟨ht.1.le, ht.2.trans hy.2⟩
    · apply hi.mono_set
      rw [uIcc_of_le hy.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hy.2
  have hfa : F a = f a := by simp [F]
  have hpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < F x :=
    (hfa.symm ▸ hp : 0 < F a).trans_le (hF (left_mem_Icc.mpr hab) hx hx.1)
  have hbound (x : ℝ) (hx : x ∈ Icc a b) : F x ≤ f x :=
    add_le_of_le_sub_left (hle x hx)
  have hlog : MonotoneOn (fun x => Real.log (F x)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx _ hy hxy => Real.log_le_log (hpos x hx) (hF hx hy hxy)
  have hd : ∀ᵐ x ∂volume.restrict (Ioc a b),
      g x / f x ≤ deriv (fun z => Real.log (F z)) x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx h
    have hx' : x ∈ Icc a b := ⟨h.1.le, h.2⟩
    have hdF : HasDerivAt F (g x) x :=
      (hx (by rwa [uIcc_of_le hab]) a (by simp)).const_add (f a)
    rw [(hdF.log (hpos x hx').ne').deriv]
    exact div_le_div_of_nonneg_left (hg x hx') (hpos x hx') (hbound x hx')
  have hmeas : IntegrableOn f (Ioc a b) :=
    (hf.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint := hlog.intervalIntegrable_deriv.left
  have hi' : IntegrableOn (fun x => g x / f x) (Ioc a b) := by
    apply hint.mono' (hi.left.aemeasurable.div hmeas.aemeasurable).aestronglyMeasurable
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioc] with x hx h
    have hx' : x ∈ Icc a b := ⟨h.1.le, h.2⟩
    rwa [Pi.div_apply, Real.norm_of_nonneg (div_nonneg (hg x hx') ((hpos x hx').le.trans (hbound x hx')))]
  refine ⟨hi', (integral_mono_ae hi' hint hd).trans ?_⟩
  have hb := right_mem_Icc.mpr hab
  have h' := hlog.intervalIntegral_deriv_mem_uIcc
  rw [intervalIntegral.integral_of_le hab, uIcc_of_le (sub_nonneg.mpr
    (hlog (by simp) (by simp) hab))] at h'
  rw [Real.log_div ((hpos b hb).trans_le (hbound b hb)).ne' hp.ne']
  refine h'.2.trans ?_
  dsimp only
  rw [hfa]
  exact sub_le_sub (Real.log_le_log (hpos b hb) (hbound b hb)) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
