module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Pair
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The normalized conditional spin product need not be positive for
every exterior. Its upper bound and its mean nevertheless control every
fixed finite moment of the difference from one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open MeasureTheory PhaseDiagram Synchronous Determinant
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose (arm)
open scoped ENNReal

variable {β δ : ℝ} {D Λ : Finset Site} {u v : Site} {n : ℕ}

private theorem moment_le (μ : ProbabilityMeasure (SpinConfiguration 2)) (X : Reading)
    (hn : 0 < n) (hp : 0 ≤ δ) (hδ : δ ≤ 1) (hX : ∀ σ, |X σ| ≤ 1 + δ) (hE : 1 - δ ≤ E μ X) :
    (∫ σ, |(X - 1) σ| ^ n ∂μ.toMeasure) ≤ 3 ^ n * δ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let Y : Reading := (3^k : ℝ) • ((1 + 2*δ) • (1 : Reading) - X)
  calc
    _ ≤ E μ Y := by
      apply integral_mono
        ((((X-1 : Reading).continuous.abs).pow _).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        (Y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      intro σ
      simp only [Y, ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one, pow_succ]
      obtain ⟨hl,hu⟩ := abs_le.mp (hX σ)
      have ht : |X σ - 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
      have hb : |X σ - 1| ≤ 1 + 2*δ - X σ := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht _) hb (abs_nonneg _) (by positivity)
    _ ≤ 3 ^ (k+1) * δ := by
      simp only [Y, map_smul, map_sub, E_one, smul_eq_mul, mul_one, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def fluctuation (β : ℝ) (D : Finset Site) (u v : Site) : Reading :=
  (spinTwoPoint (XY.freeState β) (v-u))⁻¹ • predict β D (dipole (u,v)) - 1

theorem fluctuation_norm (hβ : 0 ≤ β) (h : neighborhood D ⊆ Λ) (hu : u ∈ D)
    (hv : v ∈ D) (hg : 0 < spinTwoPoint (XY.freeState β) (v-u)) (hn : 0 < n)
    (hp : 0 ≤ δ) (hδ : δ ≤ 1) (ha : arm β D u * arm β D v ≤ δ * spinTwoPoint (XY.freeState β) (v-u)) :
    (eLpNorm (fluctuation β D u v) (n : ℝ≥0∞) (XY.freeLaw β Λ).toMeasure).toReal ≤
      (3^n * δ)^((n:ℝ)⁻¹) := by
  rw [toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal (by positivity)
    (ENNReal.natCast_ne_top n) (fluctuation β D u v).continuous.aestronglyMeasurable,
    ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_eq_abs]
  apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) _ (by positivity)
  refine moment_le _ _ hn hp hδ ?_ ?_
  · intro σ
    rw [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hg),
      inv_mul_le_iff₀ hg]
    exact (predict_upper hβ hu hv σ).trans (by linarith)
  · rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ hg]
    exact le_trans (by linarith) (predict_lower hβ h hu hv)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small
end
