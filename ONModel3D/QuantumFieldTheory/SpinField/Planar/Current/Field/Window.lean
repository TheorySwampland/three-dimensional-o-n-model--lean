module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine

/-! Harmonic calibration on the entire weak-magnetization interval.
The remaining mass and local meeting tests are only needed on the
part of this interval with box work at most one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Threshold (Side)

variable {ν : State} {δ A a : ℝ}

theorem harmonic_window (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ b : ℝ, 0 < b → ∃ c : ℝ, 0 < c ∧
    ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      c * amplitude ν (2^j) ≤ harmonic h ∧ harmonic h ≤ C * amplitude ν (2^j) := by
  obtain ⟨a,B,ha,hB,hu⟩ := neutral_bound hν hδ hA hy
  obtain ⟨d,hd,hs⟩ := Trail.small_field hν hδ hA hy zero_lt_one
  refine ⟨min a d,Real.sqrt B,lt_min ha hd,by positivity,fun b hb => ?_⟩
  obtain ⟨c,hc,hl⟩ := harmonic_lower hν hδ hA hy hb
  refine ⟨c,hc,fun j h hh hm hn => ⟨hl j h hh hm,?_⟩⟩
  have ht := hs _ (one_le_pow₀ one_le_two) h hh
    (hn.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _)))
  rw [one_mul] at ht
  rw [amplitude,← Real.sqrt_mul hB.le]
  exact ht.trans (Real.sqrt_le_sqrt (hu j h hh
    (hn.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _)))))

theorem test_of_overlap (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (ha : 0 < a)
    (hr : ∀ b : ℝ, 0 < b → ∃ R : ℝ, ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      work (2^j) h ≤ 1 → h * magnet h * ∑' x, sine h x ≤ R * harmonic h ^ 2)
    (hl : ∀ b : ℝ, 0 < b → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      work (2^j) h ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : Side in atTop,
      (h * ∑ z, periodicResponse L h z) ^ 4 ≤ K * (h * magnet h * meeting ν (2^j) h) + ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
      magnet (dose ν s) ≤ D * Real.sqrt (boxDensity ν s) := by
  obtain ⟨c,B,hc,_,hu⟩ := neutral_bound hν hδ hA hy
  refine test_of_meeting hν hδ hA hy (lt_min ha hc)
    (fun j h hh hm => hu j h hh (hm.le.trans (mul_le_mul_of_nonneg_right
      (min_le_right ..) (Real.sqrt_nonneg _)))) ?_ ?_
  · intro b hb
    obtain ⟨R,ht⟩ := hr b hb
    exact ⟨R,fun j h hh hm hn => ht j h hh hm
      (hn.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _)))⟩
  · intro b hb
    obtain ⟨K,hK,ht⟩ := hl b hb
    exact ⟨K,hK,fun j h hh hm hn => ht j h hh hm
      (hn.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
