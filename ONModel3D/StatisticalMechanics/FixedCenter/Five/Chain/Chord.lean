module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The error of interpolation is bounded by the oscillation of the derivative
times the product of the two interpolation weights. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open Set

theorem chord {f g : ℝ → ℝ} {s C : ℝ} (hs : s ∈ Icc 0 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, g t - g u ≤ C) :
    (1 - s) * f 0 + s * f 1 - f s ≤ s * (1 - s) * C := by
  rcases hs.1.eq_or_lt with h|hl
  · simp [← h]
  rcases hs.2.eq_or_lt with h|hr
  · simp [h]
  have hc : ContinuousOn f (Icc 0 1) := fun t ht => (hd t ht).continuousWithinAt
  have h' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (g t) t :=
    (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨u, hu, hgu⟩ := exists_hasDerivAt_eq_slope f g hl
    (hc.mono (Icc_subset_Icc_right hr.le))
    (fun t ht => h' _ ⟨ht.1, ht.2.trans hr⟩)
  obtain ⟨v, hv, hgv⟩ := exists_hasDerivAt_eq_slope f g hr
    (hc.mono (Icc_subset_Icc_left hl.le))
    (fun t ht => h' _ ⟨hl.trans ht.1, ht.2⟩)
  have hu' := (eq_div_iff (sub_ne_zero.mpr hl.ne')).mp hgu
  have hv' := (eq_div_iff (sub_ne_zero.mpr hr.ne')).mp hgv
  have hb' := hb v ⟨hl.le.trans hv.1.le, hv.2.le⟩ u ⟨hu.1.le, hu.2.le.trans hr.le⟩
  calc
    _ = s * (1 - s) * (g v - g u) := by
      rw [sub_zero] at hu'
      linear_combination (1 - s) * hu' - s * hv'
    _ ≤ _ := mul_le_mul_of_nonneg_left hb' (mul_nonneg hl.le (sub_nonneg.mpr hr.le))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
