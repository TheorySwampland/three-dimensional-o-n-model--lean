module

public import Mathlib.Analysis.Complex.Basic

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.Ring

/-! A geometrically summable sequence of Banach-valued coefficients
defines a genuine holomorphic marked generating function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Series

open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def generating (A : ℕ → E) (z : ℂ) : E := ∑' n : ℕ, z^(n+1) • A n

def formal (A : ℕ → E) : FormalMultilinearSeries ℂ ℂ E
  | 0 => 0
  | n+1 => ContinuousMultilinearMap.mkPiRing ℂ (Fin (n+1)) (A n)

theorem coefficient (A : ℕ → E) (n : ℕ) :
    formal A (n+1) (fun _ => 1) = A n := by
  simp [formal]

variable {A : ℕ → E} {B C : ℝ}

theorem radius_ge (hB : 0 < B) (hA : ∀ n, ‖A n‖ ≤ C*(B⁻¹)^(8*n)) :
    ENNReal.ofReal (B^8) ≤ (formal A).radius := by
  have hC : 0 ≤ C := (norm_nonneg (A 0)).trans (by simpa using hA 0)
  change ((Real.toNNReal (B^8) : ℝ≥0) : ℝ≥0∞) ≤ _
  refine (formal A).le_radius_of_bound (C*B^8) fun n => ?_
  rw [Real.toNNReal_of_nonneg (pow_nonneg hB.le _)]
  cases n with
  | zero =>
    simp only [formal,norm_zero,pow_zero,zero_mul]
    exact mul_nonneg hC (pow_nonneg hB.le _)
  | succ n =>
    rw [formal,ContinuousMultilinearMap.norm_mkPiRing]
    refine (mul_le_mul_of_nonneg_right (hA n) (pow_nonneg (pow_nonneg hB.le 8) _)).trans_eq ?_
    have hi : (B⁻¹)^(8*n) * (B^8)^n = 1 := by
      rw [pow_mul,← mul_pow,← mul_pow,inv_mul_cancel₀ hB.ne',one_pow,one_pow]
    calc
      _ = C*((B⁻¹)^(8*n) * (B^8)^n)*B^8 := by rw [pow_succ]; ring
      _ = _ := by rw [hi,mul_one]

variable [CompleteSpace E]

private theorem formal_sum_eq {z : ℂ} (hz : z ∈ Metric.eball 0 (formal A).radius) :
    (formal A).sum z = generating A z := by
  rw [FormalMultilinearSeries.sum,((formal A).summable hz).tsum_eq_zero_add]
  simp only [formal,zero_apply,zero_add,
    ContinuousMultilinearMap.mkPiRing_apply,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,generating]

/-- The radius (B^8) is obtained directly in the Banach norm. -/
theorem powerSeries (hB : 0 < B) (hA : ∀ n, ‖A n‖ ≤ C*(B⁻¹)^(8*n)) :
    HasFPowerSeriesOnBall (generating A) (formal A) 0 (ENNReal.ofReal (B^8)) := by
  have hr := radius_ge hB hA
  refine ⟨hr,ENNReal.ofReal_pos.mpr (pow_pos hB _),?_⟩
  intro z hz
  have hz' : z ∈ Metric.eball 0 (formal A).radius := (Metric.eball_subset_eball hr) hz
  rw [zero_add,← formal_sum_eq hz']
  exact ((formal A).summable hz').hasSum

theorem analytic (hB : 0 < B) (hA : ∀ n, ‖A n‖ ≤ C*(B⁻¹)^(8*n)) :
    AnalyticOnNhd ℂ (generating A) (Metric.ball 0 (B^8)) := by
  rw [← Metric.eball_ofReal]
  exact (powerSeries hB hA).analyticOnNhd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Series
end
