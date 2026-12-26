module

public import ONModel3D.StatisticalMechanics.Susceptibility.Common
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Result

/-! The planar case of response/annulus.md (1). The existing reflection
bound uses the largest normalized susceptibility up to R. The strict
power bound controls this maximum, giving a power gain in R²g(R) at
the threshold. Monotonicity then covers the entire divergence set. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Easy

open PhaseDiagram QuantumFieldTheory.SpinField
open Planar.IntegerCharge.Growth (axial_lower prefixMaximum prefixMaximum_le_power)
open NonGaussian.Threshold (free_at_chi betaChi_eq betaChi_pos axial axial_eq
  axial_nonneg axial_antitone boxSum_linear)

/-- The reflection estimate at separation 3R gives a lower bound at R
with a strictly positive gain over the inverse square. -/
theorem axial_chi :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ R : ℕ, 16 ≤ R →
      c * (R : ℝ) ^ δ ≤ (R : ℝ) ^ 2 * axial (XY.freeState NonGaussian.betaChi) R := by
  obtain ⟨ε, hε, C, hC, _, hX⟩ := Decay.Planar.boundary_power free_at_chi
  obtain ⟨b, hb, hfold⟩ := axial_lower free_at_chi
  let δ := min ε (1/2)
  let ν := XY.freeState NonGaussian.betaChi
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hu (k : ℕ) (hk : 1 ≤ k) :
      NonGaussian.boxSum ν k ≤ C * (k : ℝ) ^ (3/2 + (1/2 - δ)) := by
    refine (hX k hk).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hk) ?_) hC.le)
    linarith only [show δ ≤ ε from min_le_left _ _]
  refine ⟨δ, b / C, hδ, div_pos hb hC, fun R hR => ?_⟩
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hm := prefixMaximum_le_power (sub_nonneg.mpr (show δ ≤ 1/2 from min_le_right _ _))
    hC.le hu (show 1 ≤ R by omega)
  have ha := axial_antitone free_at_chi (show R ≤ 3 * R by omega)
  have he : (R : ℝ) ^ (1/2 - δ) * (R : ℝ) ^ (3/2 : ℝ) * (R : ℝ) ^ δ = (R : ℝ) ^ 2 := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr,
      show 1/2 - δ + 3/2 + δ = 2 by ring, Real.rpow_two]
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  calc
    _ ≤ prefixMaximum ν R * (R : ℝ) ^ (3/2 : ℝ) * axial ν (3 * R) * (R : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_right (hfold R hR) (by positivity)
    _ ≤ C * (R : ℝ) ^ (1/2 - δ) * (R : ℝ) ^ (3/2 : ℝ) * axial ν R * (R : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity))
        ha (axial_nonneg free_at_chi _) (by positivity)) (by positivity)
    _ = _ := by rw [← he]; ring

/-- A common constant for all divergent temperatures and all three axes. -/
theorem planar :
    ∃ c : ℝ, 0 < c ∧ ∀ β ∈ divergenceSet 2, ∀ R : ℕ, 16 ≤ R → ∀ k : Fin 3,
      c * Real.log R ≤ (R : ℝ) * correlation (isotropicState 2 β) (Pi.single k (R : ℤ)) *
        boxSum (isotropicState 2 β) R := by
  obtain ⟨δ, b, hδ, hb, h⟩ := axial_chi
  let L := 2 / (12 * Real.exp 2 * NonGaussian.betaChi)
  have hL : 0 < L := by have := betaChi_pos; unfold L; positivity
  refine ⟨b * δ * L, by positivity, fun β hd R hR k => ?_⟩
  have hβ : 0 < β := hd.1
  have hχ : NonGaussian.betaChi ≤ β := by
    rw [betaChi_eq, ← Set.mem_Ici, ← Threshold.planar_threshold.2.2.2.1]
    exact (Common.divergence_iff le_rfl).mp hd
  have hmono := Threshold.free_twoPoint_mono betaChi_pos.le hχ
  rw [XY.freeState_eq_isotropic hβ.le (uniqueIsotropic_two hβ)] at hmono
  let ν := XY.freeState NonGaussian.betaChi
  have hg : axial ν R ≤ correlation (isotropicState 2 β) (Pi.single k (R : ℤ)) :=
    (axial_eq free_at_chi k R).symm.le.trans (hmono _)
  have hx : L * R ≤ boxSum (isotropicState 2 β) R :=
    (boxSum_linear free_at_chi R).trans (Finset.sum_le_sum fun x _ => hmono x)
  have hl := (le_div_iff₀' hδ).mp (Real.log_le_rpow_div (Nat.cast_nonneg R) hδ)
  calc
    _ = b * (δ * Real.log R) * L := by ring
    _ ≤ b * (R : ℝ) ^ δ * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hb.le) hL.le
    _ ≤ (R : ℝ) ^ 2 * axial ν R * L := mul_le_mul_of_nonneg_right (h R hR) hL.le
    _ = (R : ℝ) * axial ν R * (L * R) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hx (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) ((axial_nonneg free_at_chi _).trans hg))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Easy
