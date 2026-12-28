module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Cost

/-! Field test in terms of the neutral-charge comparison, transverse
mass, and a local meeting inequality for the homogeneous response.
Only the latter two estimates are needed at small box work. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter NonGaussian Threshold
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Threshold (Side)

variable {ν : State} {δ A a B : ℝ}

theorem test_of_meeting (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (ha : 0 < a)
    (hk : ∀ j : ℕ, ∀ h : ℝ, 0 < h → magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j))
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
  obtain ⟨e,D,he,hD,hk'⟩ := neutral_inner hν ha hk
  refine test_of_neutral hν hδ hA hy (lt_min ha he) (zero_lt_one.trans_le hD)
    (fun j h hh hm => hk' _ (one_le_pow₀ one_le_two) h hh
      (hm.le.trans (mul_le_mul_of_nonneg_right (min_le_right ..)
        (Real.sqrt_nonneg _))) j le_rfl) fun b hb => ?_
  obtain ⟨R,hr'⟩ := hr b hb
  obtain ⟨K,hK,hl'⟩ := hl b hb
  obtain ⟨C,hC,hc⟩ := meeting_bound hν hδ hA hy hb hD R
  refine ⟨K*C,by positivity,fun j h hh hm hm' hw ε hε => ?_⟩
  have hm₁ := hm'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _))
  have hm₂ := hm'.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _))
  have ht := (hc j h hh hm (hk' _ (one_le_pow₀ one_le_two) h hh hm₂) hw
    (hr' j h hh hm hm₁ hw)).2
  filter_upwards [hl' j h hh hm hm₁ hw ε hε] with L hL
  exact hL.trans (add_le_add ((mul_le_mul_of_nonneg_left ht hK.le).trans_eq
    (by ring)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
