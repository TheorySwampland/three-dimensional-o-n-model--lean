module

public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Definition
import MaximalCorrelation.Covariance
import Mathlib.Tactic

/-! Variance and covariance of the centered block sum. In the mixed terms
the block variance saves five hundredths of a power, while the paired
spectrum loses at most two hundredths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X U T F : Ω → ℝ} {B A C E x a c y z : ℝ}

private theorem covariance_estimate (hX : MemLp X 2 μ) (hU : MemLp U 2 μ)
    (hx : 1 ≤ x) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : variance X μ ≤ B * x^395) (hc : variance U μ ≤ C * x^402) :
    |covariance X U μ| ≤ √(B*C) * x^399 := by
  have hx' := zero_lt_one.trans_le hx
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp ?_
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hB hC), ← pow_mul]
  refine (QFTInfra.LatticeMaximalCorrelation.covariance_sq_le hX hU).trans ?_
  calc
    _ ≤ B * x^395 * (C * x^402) := mul_le_mul hb hc (variance_nonneg _ _) (by positivity)
    _ = B*C * x^797 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (mul_nonneg hB hC)

private theorem variance_identity (hX : MemLp X 2 μ) (hU : MemLp U 2 μ) (hT : MemLp T 2 μ)
    (he : U = fun ω => X ω - 2*a*T ω + c) :
    4 * a^2 * variance T μ = variance X μ - 2 * covariance X U μ + variance U μ := by
  have h : (fun ω => X ω - U ω) = fun ω => 2*a*T ω - c := by
    rw [he]
    funext ω
    ring
  rw [← variance_fun_sub hX hU, h,
    variance_sub_const (hT.const_mul (2*a)).aestronglyMeasurable, variance_const_mul]
  ring

private theorem covariance_identity (hX : MemLp X 2 μ) (hF : MemLp F 2 μ) (hT : MemLp T 2 μ)
    (he : U = fun ω => X ω - 2*a*T ω + c) :
    covariance U F μ = covariance X F μ - 2*a*covariance F T μ := by
  rw [he, covariance_add_const_left (X := fun ω => X ω - 2*a*T ω)
    ((hX.sub (hT.const_mul (2*a))).integrable one_le_two),
    covariance_fun_sub_left hX (hT.const_mul (2*a)) hF, covariance_const_mul_left,
    covariance_comm T F]

def varianceCost (B A C E : ℝ) := B + 2*√(B*(A+2*C)) + A + 2*E

def covarianceCost (B A C E : ℝ) := (√(B*(A+2*C)) + A + 2*E)/2

theorem variance_compare (hX : MemLp X 2 μ) (hU : MemLp U 2 μ) (hT : MemLp T 2 μ)
    (he : U = fun ω => X ω - 2*a*T ω + c) (hx : 1 ≤ x)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : variance X μ ≤ B * x^395)
    (hu : |variance U μ - 2*y| ≤ A * x^399) (hy : y ≤ C * x^402)
    (hz : |y-z| ≤ E * x^399) :
    |4 * a^2 * variance T μ - 2*z| ≤ varianceCost B A C E * x^399 := by
  have hb' := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 395 ≤ 399)) hB)
  have hv : variance U μ ≤ (A+2*C) * x^402 := by
    have hh := hu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (by decide : 399 ≤ 402)) hA)
    linarith only [(abs_le.mp hh).2,hy]
  have hh := covariance_estimate hX hU hx hB (by positivity) hb hv
  rw [variance_identity hX hU hT he, varianceCost]
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  obtain ⟨hh₁,hh₂⟩ := abs_le.mp hh
  exact abs_le.mpr ⟨by linarith only [hu₁,hz₁,hh₂,variance_nonneg X μ,hb'],
    by linarith only [hu₂,hz₂,hh₁,hb']⟩

theorem covariance_compare (hX : MemLp X 2 μ) (hF : MemLp F 2 μ) (hT : MemLp T 2 μ)
    (he : U = fun ω => X ω - 2*a*T ω + c) (hx : 1 ≤ x)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : variance X μ ≤ B * x^395)
    (hf : variance F μ ≤ 2*z + A * x^399) (hz : z ≤ C * x^402)
    (hu : |covariance U F μ - 2*y| ≤ A * x^399) (hy : |y-z| ≤ E * x^399) :
    |a * covariance F T μ + z| ≤ covarianceCost B A C E * x^399 := by
  have hv : variance F μ ≤ (A+2*C) * x^402 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 399 ≤ 402)) hA
    linarith only [hf,hz,hh]
  have hh := covariance_estimate hX hF hx hB (by positivity) hb hv
  rw [covariance_identity hX hF hT he] at hu
  rw [covarianceCost]
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  obtain ⟨hh₁,hh₂⟩ := abs_le.mp hh
  exact abs_le.mpr ⟨by linarith only [hu₂,hy₂,hh₁],
    by linarith only [hu₁,hy₁,hh₂]⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected
end
