module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Compare
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two selected scales with slowly growing loss have the charge
regularity needed at the fusion exponent. A bounded increment of the
saved loss compares their unsmoothed ratios in the required direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open History NonGaussian Budget Qualification Threshold Long.Range
open Long.Profile (Selected)
open Scaling.Collision.Fusion (A B GoodAt Slope)

variable {ν : State} {η : ℝ}

private theorem enlarge {X : ℕ → ℝ} {d C K : ℝ} {R : ℕ}
    (h : Charge.Regular X d K R) (hx : 0 < X R) (hk : K ≤ C) :
    Charge.Regular X d C R := by
  intro r hr hR
  exact (h r hr hR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (by positivity) _)) hx.le)

theorem mass_bound (hν : IsFreeBoundaryState betaChi ν) {d : ℝ}
    (hd : 0 ≤ d) (he : d ≤ 1 + η) {i : ℕ} (hi : Selected ν η i) :
    Charge.Regular (boxSum ν) d ((2:ℝ)^(0+d)) (2^i) := by
  apply regular_of_log (boxSum_pos hν) (boxSum_mono hν) hd
  intro k hk
  linarith only [IsRecord.of_le hi he k hk]

private theorem ratio_bound (hν : IsFreeBoundaryState betaChi ν) {i j : ℕ} {D : ℝ}
    (hi : |saved ν (3-η/2) i - (density ν i - charge ν i)| ≤ D)
    (hj : |saved ν (3-η/2) j - (density ν j - charge ν j)| ≤ D)
    (hd : saved ν (3-η/2) j - saved ν (3-η/2) i ≤ 1) :
    A ν (2^j) * B ν (2^i) ≤ (2:ℝ)^(2*D+1) * (A ν (2^i) * B ν (2^j)) := by
  have ha (n : ℕ) : 0 < A ν (2^n) := boxDensity_pos hν (by positivity)
  have hb (n : ℕ) : 0 < B ν (2^n) := amplitude_pos hν _
  have hA (n : ℕ) : Real.logb 2 (A ν (2^n)) = density ν n := log_density hν _
  have hB (n : ℕ) : Real.logb 2 (B ν (2^n)) = charge ν n := rfl
  apply (Real.logb_le_logb one_lt_two (mul_pos (ha j) (hb i))
    (mul_pos (by positivity) (mul_pos (ha i) (hb j)))).mp
  rw [Real.logb_mul (ha j).ne' (hb i).ne',
    Real.logb_mul (by positivity) (mul_pos (ha i) (hb j)).ne',
    Real.logb_mul (ha i).ne' (hb j).ne', Real.logb_rpow two_pos (by norm_num),
    hA, hA, hB, hB]
  linarith only [hd, (abs_le.mp hi).2, (abs_le.mp hj).1]

theorem pair (hν : IsFreeBoundaryState betaChi ν) {η : ℝ} (hη : 0 < η) (hη' : η < 1/8) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j : ℕ, Selected ν η i → Selected ν η j →
      Slow (saved ν (3-η/2)) (η/2) i → Slow (saved ν (3-η/2)) (η/2) j →
      saved ν (3-η/2) j - saved ν (3-η/2) i ≤ 1 →
      GoodAt ⟨2-η/2, by linarith, by linarith⟩ ν C i j := by
  let ρ : Slope := ⟨2-η/2, by linarith, by linarith⟩
  have hp : 1 < 1 + η := by linarith only [hη]
  have hρ : 0 ≤ 3 - η/2 := by linarith only [hη']
  have hr : 3 - η/2 < 3 := by linarith only [hη]
  have hgap : 4 - (1 + η) < 3 - η/2 := by linarith only [hη]
  obtain ⟨K,hK,hreg⟩ := narrow hν hp hρ hr hgap (half_pos hη)
  obtain ⟨D,hD,hcmp⟩ := History.compare hν hp hρ hr hgap
  have he : 3 - (1+η) + η/2 = ρ.val := by change _ = 2 - η/2; ring
  rw [he] at hreg
  let C := max ((2:ℝ)^(0+(3-ρ.val))) (K * (2:ℝ)^(2*D+1))
  have hl : K * (2:ℝ)^(2*D+1) ≤ C := le_max_right ..
  have hk : K ≤ C := (le_mul_of_one_le_right (zero_le_one.trans hK)
    (Real.one_le_rpow one_le_two (by positivity))).trans hl
  have hm {n : ℕ} (hn : Selected ν η n) :
      Charge.Regular (boxSum ν) (3-ρ.val) C (2^n) := by
    have h₁ : 0 ≤ 3 - ρ.val := by linarith only [ρ.property.2]
    have h₂ : 3 - ρ.val ≤ 1 + η := by change 3 - (2 - η/2) ≤ _; linarith only [hη]
    exact enlarge (mass_bound hν h₁ h₂ hn) (boxSum_pos hν _) (le_max_left ..)
  refine ⟨C,hK.trans hk,fun i j hi hj hsi hsj hd => ⟨hm hi,hm hj,
    enlarge (hreg j hj hsj) (amplitude_pos hν _) hk,?_⟩⟩
  have hw : NearLeg.width ν ρ.val i ≤ K * B ν (2^i) :=
    (dyadicWeight_le_weight ..).trans ((regular_iff_weight (by positivity)).mp (hreg i hi hsi))
  have ha (n : ℕ) : 0 < A ν (2^n) := boxDensity_pos hν (by positivity)
  refine (mul_le_mul_of_nonneg_left hw (ha j).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (ratio_bound hν (hcmp i hi) (hcmp j hj) hd)
    (zero_le_one.trans hK)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (mul_pos (ha i) (amplitude_pos hν _)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
