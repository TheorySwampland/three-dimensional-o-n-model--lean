module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Series.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Series.Contraction
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! The geometric majorant is common to the entire closed circle and
holds in the operator norm before evaluating an actual table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Series

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : ℕ → E} {B C : ℝ}

private theorem ratio_nonneg (hB : 1 < B) : 0 ≤ (B⁻¹)^3 :=
  pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hB).le) _

private theorem ratio_lt_one (hB : 1 < B) : (B⁻¹)^3 < 1 :=
  pow_lt_one₀ (inv_nonneg.mpr (zero_lt_one.trans hB).le) (inv_lt_one_of_one_lt₀ hB) (by decide)

omit [CompleteSpace E] in
private theorem majorant (hB : 1 < B) (hA : ∀ n, ‖A n‖ ≤ C*(B⁻¹)^(8*n))
    {z : ℂ} (hz : ‖z‖ ≤ B^5) (n : ℕ) :
    ‖z^(n+1) • A n‖ ≤ (C*B^5)*((B⁻¹)^3)^n := by
  have hB' := zero_lt_one.trans hB
  have hq : B^5*(B⁻¹)^8 = (B⁻¹)^3 := by
    rw [show (8:ℕ) = 5+3 by decide,pow_add,← mul_assoc,← mul_pow,
      mul_inv_cancel₀ hB'.ne',one_pow,one_mul]
  calc
    _ = ‖z‖^(n+1) * ‖A n‖ := by rw [norm_smul,norm_pow]
    _ ≤ (B^5)^(n+1) * (C*(B⁻¹)^(8*n)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (hA n) (norm_nonneg _)
        (pow_nonneg (pow_nonneg hB'.le _) _)
    _ = (C*B^5)*((B^5)^n * ((B⁻¹)^8)^n) := by rw [pow_succ,pow_mul]; ring
    _ = _ := by rw [← mul_pow,hq]

private theorem summable_majorant (hB : 1 < B) (C : ℝ) :
    Summable (fun n : ℕ => (C*B^5)*((B⁻¹)^3)^n) :=
  (summable_geometric_of_lt_one (ratio_nonneg hB) (ratio_lt_one hB)).mul_left _

theorem hasSum_on (hB : 1 < B) (hA : ∀ n, ‖A n‖ ≤ C*(B⁻¹)^(8*n))
    {z : ℂ} (hz : ‖z‖ ≤ B^5) :
    HasSum (fun n : ℕ => z^(n+1) • A n) (generating A z) :=
  ((summable_majorant hB C).of_norm_bounded (majorant hB hA hz)).hasSum

theorem uniform (hB : 1 < B) (hA : ∀ n, ‖A n‖ ≤ C*(B⁻¹)^(8*n)) :
    TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, z^(n+1) • A n) (generating A) atTop
      (Metric.closedBall 0 (B^5)) := by
  refine tendstoUniformlyOn_tsum_nat (summable_majorant hB C) fun n z hz => ?_
  exact majorant hB hA (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz) n

omit [CompleteSpace E] in
theorem norm_le (hB : 1 < B) (hA : ∀ n, ‖A n‖ ≤ C*(B⁻¹)^(8*n))
    {z : ℂ} (hz : ‖z‖ ≤ B^5) :
    ‖generating A z‖ ≤ (C*B^5)/(1-(B⁻¹)^3) := by
  have hs := summable_majorant hB C
  have hnorm : Summable (fun n : ℕ => ‖z^(n+1) • A n‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (majorant hB hA hz)
  calc
    _ ≤ ∑' n, ‖z^(n+1) • A n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (C*B^5)*((B⁻¹)^3)^n := hnorm.tsum_le_tsum (majorant hB hA hz) hs
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (ratio_nonneg hB) (ratio_lt_one hB),
        div_eq_mul_inv]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : ℕ → V →L[ℂ] E}

theorem apply (hB : 1 < B) (hF : ∀ n, ‖F n‖ ≤ C*(B⁻¹)^(8*n))
    {z : ℂ} (hz : ‖z‖ ≤ B^5) (x : V) :
    generating F z x = ∑' n : ℕ, z^(n+1) • F n x := by
  let L := ContinuousLinearMap.apply ℂ E x
  change L (∑' n : ℕ, z^(n+1) • F n) = _
  rw [L.map_tsum (hasSum_on hB hF hz).summable]
  simp only [map_smul,L,ContinuousLinearMap.apply_apply]

theorem analytic_apply (hB : 0 < B) (hF : ∀ n, ‖F n‖ ≤ C*(B⁻¹)^(8*n)) (x : V) :
    AnalyticOnNhd ℂ (fun z => generating F z x) (Metric.ball 0 (B^8)) := by
  intro z hz
  exact ((ContinuousLinearMap.apply ℂ E x).analyticAt _).comp (analytic hB hF z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Series
end
