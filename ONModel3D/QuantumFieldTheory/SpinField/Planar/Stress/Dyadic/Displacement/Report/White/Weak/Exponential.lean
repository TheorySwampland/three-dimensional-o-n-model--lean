module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Recovery
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Summing a factorial replica estimate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White

open MeasureTheory Filter
open scoped Topology

namespace Weak


variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → ℝ} {t D : ℝ}

/-- The odd moments need only an upper bound. The absolute series
is integrable by compactness for each individual finite table. -/
theorem exponential (hF : Continuous F) (ht : 0 ≤ t) (hD : 0 ≤ D) (hd : t * D ≤ 1/2)
    (hm : ∀ n : ℕ, (∫ ω, F ω ^ n ∂μ) ≤ n.factorial * D^n) :
    (∫ ω, Real.exp (t * F ω) ∂μ) ≤ 2 := by
  let u (n : ℕ) (ω : Ω) := (t * F ω)^n / (n.factorial : ℝ)
  have hu (n : ℕ) : Continuous (u n) := ((continuous_const.mul hF).pow n).div_const _
  have he (x : ℝ) : HasSum (fun n : ℕ => x^n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hn (ω : Ω) : HasSum (fun n => ‖u n ω‖) (Real.exp |t * F ω|) := by
    simpa only [u, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using he |t * F ω|
  have hi : HasSum (fun n => ∫ ω, u n ω ∂μ) (∫ ω, Real.exp (t * F ω) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun n ω => ‖u n ω‖)
      (fun n => (hu n).aestronglyMeasurable) (fun n => .of_forall fun _ => le_rfl)
      (.of_forall fun ω => (hn ω).summable) ?_ (.of_forall fun ω => he (t * F ω))
    simp_rw [fun ω => (hn ω).tsum_eq]
    exact (continuous_const.mul hF).abs.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  refine hasSum_le (fun n => ?_) hi hg
  simp only [u, mul_pow, integral_div, integral_const_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg ht hD) hd n)
  rw [div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ)), mul_pow]
  exact (mul_le_mul_of_nonneg_left (hm n) (pow_nonneg ht n)).trans_eq (by ring)

end Weak

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White
end
