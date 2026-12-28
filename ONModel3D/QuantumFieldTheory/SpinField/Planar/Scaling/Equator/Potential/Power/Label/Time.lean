module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Smoothing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! An ordinary compactly supported time test supplies the bounded
marginals for both translated labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

open scoped ENNReal

/-- Continuity suffices for the measure and its support. Derivatives
of the test are only needed in the motion estimates. -/
structure Time (φ : ℝ → ℝ) : Prop where
  continuous : Continuous φ
  compact : HasCompactSupport φ
  nonnegative : ∀ t, 0 ≤ φ t
  mass : ∫ t, φ t = 1

def distribution (φ : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (φ t))

namespace Time

variable {φ : ℝ → ℝ}

theorem probability (h : Time φ) : IsProbabilityMeasure (distribution φ) := by
  have hi : Integrable φ := h.continuous.integrable_of_hasCompactSupport h.compact
  constructor
  rw [distribution, withDensity_apply _ .univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h.nonnegative), h.mass,
    ENNReal.ofReal_one]

theorem integral (h : Time φ) (f : ℝ → ℝ) :
    (∫ u, f u ∂distribution φ) = ∫ u, φ u * f u := by
  rw [distribution, integral_withDensity_eq_integral_toReal_smul
    h.continuous.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun u => by
    simp only [ENNReal.toReal_ofReal (h.nonnegative u), smul_eq_mul])

theorem support (h : Time φ) : ∃ L : ℝ, 0 < L ∧ ∀ᵐ t ∂distribution φ, |t| ≤ L := by
  obtain ⟨L, hl, hk⟩ := (show IsCompact (tsupport φ) from h.compact).isBounded.exists_pos_norm_lt
  refine ⟨L, hl, (ae_withDensity_iff h.continuous.measurable.ennreal_ofReal).mpr ?_⟩
  exact .of_forall fun t ht => (Real.norm_eq_abs t).symm.trans_le
    (hk _ (subset_tsupport φ (show φ t ≠ 0 from fun he => ht (by simp [he])))).le

theorem bounded (h : Time φ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ distribution φ ≤ C • (volume : Measure ℝ) := by
  obtain ⟨D, hd, hk⟩ := (IsCompact.image h.compact h.continuous).isBounded.exists_pos_norm_lt
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_ne_top, ?_⟩
  rw [← withDensity_const]
  apply withDensity_mono
  refine .of_forall fun t => ENNReal.ofReal_le_ofReal ?_
  by_cases ht : φ t = 0
  · exact ht.le.trans hd.le
  have hh := hk _ (mem_image_of_mem φ (subset_tsupport φ ht))
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonnegative _)] at hh
  exact hh.le

end Time

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
