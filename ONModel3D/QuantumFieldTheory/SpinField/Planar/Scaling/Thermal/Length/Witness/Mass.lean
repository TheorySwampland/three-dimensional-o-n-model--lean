module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Deficit

/-! The full peak history already places its endpoint in a bounded
mass window. This applies to the one-root comparisons at the wired
ends even when no mass restriction was imposed there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)

theorem Weak.Peak.mass :
    ∃ D > (0:ℝ), ∀ β : Band, ∀ i, Weak.Peak β i → (2:ℝ)^i * m β ≤ D := by
  obtain ⟨N,c,hN,hc,h⟩ := Record.Axis.restricted_multiple 2 (p := 1) le_rfl
    (show (0:ℝ) < 2 by norm_num)
  have hβ := NonGaussian.Threshold.betaChi_pos
  let t := m (betaChi/2)
  have hu : betaChi/2 ∈ Set.Ioc 0 betaChi := ⟨half_pos hβ,half_le_self hβ.le⟩
  have ht : 0 ≤ t := m_nonneg hu
  have hC := pointDecayConstant_pos
  refine ⟨max (N*t+1) (-Real.log (c/pointDecayConstant)),lt_of_lt_of_le
    (by positivity) (le_max_left ..),fun β i hp => ?_⟩
  have hb := in_band β.property
  rcases le_or_gt N (2^i) with hi|hi
  · have hl := h (free_regular hb) hi (hp.regular hb)
    have hh : g β i ≤ pointDecayConstant * Packing.density β i :=
      Record.Axis.regular_upper (free_regular hb) (hN.trans hi)
    have he := (axial_add_le_exp hb (2^i) (2^i)).trans
      (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    rw [two_mul] at hl
    have hh' := hl.trans he
    rw [← mul_assoc, Nat.cast_pow, Nat.cast_two] at hh'
    have hr := le_of_mul_le_mul_right hh' (Packing.density_pos hb i)
    have hs := Real.log_le_log (div_pos hc hC) ((div_le_iff₀ hC).mpr hr)
    rw [Real.log_exp] at hs
    exact le_trans (by linarith only [hs]) (le_max_right ..)
  · refine le_trans ?_ (le_max_left ..)
    have hi' : (2:ℝ)^i ≤ N := by exact_mod_cast hi.le
    exact (mul_le_mul hi' (m_antitoneOn_Ioc hu hb β.property.1) (m_nonneg hb)
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
