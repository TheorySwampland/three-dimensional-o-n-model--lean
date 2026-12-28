module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Triangle

/-! Bounded upward variation of the ratio of the two axial
harmonics in a mass window. The argument stays at finite distances
and chooses every constant before the temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Critical (slidingConstant)
open Collision.Fusion (B)

variable {D c C : ℝ}

/-- The sliding bound suffices for the initial charge history. In
particular, the improvement of the upper power is not needed here. -/
theorem Meeting.regular_two (h : Meeting D) (hc : 0 < c) (hd : Density D c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ j : ℕ, (2:ℝ)^j * m β ≤ D →
      Charge.Regular (Qualification.amplitude (XY.freeState β)) (-(2:ℝ)) C (2^j) := by
  have hu : Upper D 2 (Real.logb 2 slidingConstant) :=
    fun _ hb _ _ hij _ => dyadic_upper (in_band hb) hij
  obtain ⟨C,_,hr⟩ := h.amplitude_regular hc hd (by norm_num) hu
  refine ⟨max 1 C,le_max_left ..,fun β hb j hw r h₁ h₂ => ?_⟩
  exact (hr β hb j hw r h₁ h₂).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (Ratio.amplitude_pos (in_band hb).1 _).le)

namespace Ratio

private theorem initial (β : Band) {i j N : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    relative β j ≤ (g (betaChi / 2) N ^ 2)⁻¹ * relative β i := by
  have hβ := in_band β.property
  have h₀ := half_pos betaChi_pos
  have he : 0 < g (betaChi/2) N := free_axial_pos h₀ _
  have hm (k : ℕ) (hk : k ≤ N) : g (betaChi/2) N ≤ g β k :=
    (StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono h₀.le β.property.1 _).trans
      ((free_regular hβ).axial_antitone (Nat.pow_le_pow_right (by decide) hk))
  have hl : g (betaChi/2) N ≤ relative β i := by
    refine (hm i (hij.trans hj)).trans ?_
    rw [relative,le_div_iff₀ (free_axial_pos hβ.1 _)]
    exact (sq _).ge.trans (square_le_amplitude hβ.1.le _)
  have hu : relative β j ≤ 1 / g (betaChi/2) N :=
    div_le_div₀ zero_le_one (amplitude_le_one hβ.1.le _) he (hm j hj)
  exact (hu.trans_eq (by field_simp : 1 / g (betaChi/2) N =
    (g (betaChi/2) N ^ 2)⁻¹ * g (betaChi/2) N)).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))

/-- Only the two endpoints need be qualified for the actual ratio
comparison. No regularity is assumed at intervening radii. -/
theorem bounded (hc : 0 < c) (hd : Density D c) (hC : 1 ≤ C) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ, i ≤ j →
      (2:ℝ)^j * m β ≤ D →
      Charge.Regular (B (XY.freeState β)) (-(2:ℝ)) C (2^i) →
      Charge.Regular (B (XY.freeState β)) (-(2:ℝ)) C (2^j) →
        relative β j ≤ Q * relative β i := by
  obtain ⟨Q,_,N,hQ⟩ := at_records hc hd hC
  let W := max Q (g (betaChi / 2) N ^ 2)⁻¹
  refine ⟨max 1 W,le_max_left ..,fun β hb i j hij hw hi hj => ?_⟩
  have hp := (relative_pos (in_band hb).1 i).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
  rcases le_total N j with h|h
  · exact (hQ ⟨β,hb⟩ i j hij h hw hi hj).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  · exact (initial ⟨β,hb⟩ hij h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

end Ratio

theorem Meeting.ratio (h : Meeting D) (hc : 0 < c) (hd : Density D c) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ, i ≤ j →
      (2:ℝ)^j * m β ≤ D → relative β j ≤ Q * relative β i := by
  obtain ⟨C,hC,hr⟩ := h.regular_two hc hd
  obtain ⟨Q,hQ,hq⟩ := Ratio.bounded hc hd hC
  exact ⟨Q,hQ,fun β hb i j hij hw => hq β hb i j hij hw
    (hr β hb i (dyadic_mono (in_band hb) hij hw)) (hr β hb j hw)⟩

/-- Uniform one-sided comparison with a nonnegative logarithmic loss.
The two-point hypotheses are just the meeting and axial density bounds. -/
theorem Meeting.comparison (h : Meeting D) (hc : 0 < c) (hd : Density D c) :
    ∃ M : ℝ, 0 ≤ M ∧ Comparison D M := by
  obtain ⟨Q,hQ,hq⟩ := h.ratio hc hd
  have hp := zero_lt_one.trans_le hQ
  refine ⟨Real.logb 2 Q,?_,fun β hb i j hij hw => ?_⟩
  · simpa only [Real.logb_one] using Real.logb_le_logb_of_le one_lt_two zero_lt_one hQ
  have hr := relative_pos (in_band hb).1
  have h' := Real.logb_le_logb_of_le one_lt_two (hr j) (hq β hb i j hij hw)
  rw [Real.logb_mul hp.ne' (hr i).ne',add_comm] at h'
  exact h'

theorem Wire.Input.comparison (hw : Wire.Input) (h : Meeting D) :
    ∃ M : ℝ, 0 ≤ M ∧ Comparison D M := by
  obtain ⟨c,hc,hd⟩ := hw.density D
  exact h.comparison hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
