module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Magnetic

/-! A twist bound and a common lower density imply the absolute
three-halves estimate at every integer radius of the mass window.
This conclusion precedes any uniform ordinary one-root estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {D c : ℝ}

theorem Density.absolute (hd : Density D c) (hc : 0 < c) (ht : Current.BoundedTwist) :
    ∃ a > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ R : ℕ,
      1 ≤ R → (R:ℝ)*m β ≤ D → a * (R:ℝ)^(3/2:ℝ) ≤ X β R := by
  obtain ⟨a,ha,he⟩ := Witness.density_lower ht hc
  obtain ⟨J,hJ⟩ := eventually_atTop.mp he
  let p := (3/2:ℝ)
  have hp : 0 < p := by norm_num [p]
  refine ⟨min (a/2^p) (((2:ℝ)^J)^p)⁻¹,by positivity,fun β hb R hR hw => ?_⟩
  let j := Nat.log 2 R
  have hβ := in_band hb
  have hl : 2^j ≤ R := Nat.pow_log_le_self _ (show R ≠ 0 by omega)
  have hu : R < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
  rcases le_or_gt J j with hj|hj
  · have hx := hJ j hj ⟨β,hb⟩ (hd β hb _ (one_le_pow₀ one_le_two) (window_mono hβ hl hw))
    have hs : (R:ℝ) ≤ 2^j * 2 := by
      rw [← pow_succ]
      exact_mod_cast hu.le
    refine le_trans ?_ (hx.trans (mono hβ hl))
    refine (mul_le_mul (min_le_left ..) (Real.rpow_le_rpow (Nat.cast_nonneg _) hs hp.le)
      (by positivity) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    change a / 2^p * (((2:ℝ)^j)^p * 2^p) = a * ((2:ℝ)^j)^p
    field_simp
  · have hs : (R:ℝ) ≤ 2^J := by
      exact_mod_cast hu.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    refine le_trans ?_ (one_le_susceptibility (free_regular hβ).nonneg _)
    exact (mul_le_mul (min_le_right ..) (Real.rpow_le_rpow (Nat.cast_nonneg _) hs hp.le)
      (by positivity) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
