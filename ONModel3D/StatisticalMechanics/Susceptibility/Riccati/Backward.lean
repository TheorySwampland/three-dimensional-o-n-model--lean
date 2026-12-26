module

public import ONModel3D.StatisticalMechanics.Susceptibility.Riccati.Root
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A scalar comparison for the smoothed sum of square roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati

open Set

/-- Compare the reciprocal with the affine majorant of slope h on [t,h].
This only uses the Riccati inequality away from zero. -/
theorem backward {F : ℝ → ℝ} {h : ℝ}
    (hp : ∀ s, 0 < s → 0 < F s)
    (hd : ∀ s, 0 < s → DifferentiableAt ℝ F s)
    (hb : ∀ s, 0 < s → -(s * F s ^ 2) ≤ deriv F s)
    (hh : 0 < h) (hsmall : h ^ 2 * F h ≤ 1/2) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    F t ≤ (h ^ 2)⁻¹ := by
  have hder (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun u => (F u)⁻¹) (-deriv F s / (F s)^2) s :=
    (hd s hs).hasDerivAt.fun_inv (hp s hs).ne'
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope (fun s => (F s)⁻¹)
    (fun s => -deriv F s / F s ^ 2) ht.2
    (fun s hs => (hder s (ht.1.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => hder s (ht.1.trans hs.1))
  have hu0 := ht.1.trans hu.1
  have h1 : -deriv F u / F u ^ 2 ≤ u := by
    rw [div_le_iff₀ (pow_pos (hp u hu0) 2)]
    linarith only [hb u hu0]
  rw [he, div_le_iff₀ (sub_pos.mpr ht.2)] at h1
  have h2 : (F h)⁻¹ - (F t)⁻¹ ≤ h ^ 2 := by
    refine h1.trans ?_
    rw [sq]
    exact mul_le_mul hu.2.le (sub_le_self _ ht.1.le) (sub_nonneg.mpr ht.2.le) hh.le
  have h3 : 2 * h^2 ≤ (F h)⁻¹ := by
    rw [← one_div, le_div_iff₀ (hp h hh)]
    linarith only [hsmall]
  rw [← one_div, le_div_iff₀ (pow_pos hh 2), mul_comm, ← le_div_iff₀ (hp t ht.1), one_div]
  linarith only [h2, h3]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati
end
