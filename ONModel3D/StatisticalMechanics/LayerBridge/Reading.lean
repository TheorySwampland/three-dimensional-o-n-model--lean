module

public import ONModel3D.StatisticalMechanics.Lateral.Array
import all ONModel3D.StatisticalMechanics.Lateral.Extraction
import Mathlib.Tactic.Linarith

/-! Logarithmic lower bound for one transverse grid of readings in
ising-ii/lateral.md, lines 57–79. Only translations parallel to the
plane are used to identify the expectations of the individual terms. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory Lateral

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)} {k : Fin 3} {t : ℝ}

private theorem small_reading (F : C(SpinConfiguration N, ℝ))
    (hs : |t| ≤ 1 / (2 * ‖F‖ + 1)) (σ : SpinConfiguration N) : |t * F σ| ≤ 1/2 := by
  have hf : |F σ| ≤ ‖F‖ := by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm σ
  rw [abs_mul]
  refine (mul_le_mul hs hf (abs_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * ‖F‖ + 1)]
  linarith

private theorem factor_pos (F : C(SpinConfiguration N, ℝ))
    (hs : |t| ≤ 1 / (2 * ‖F‖ + 1)) (σ : SpinConfiguration N) : 0 < 1 + t * F σ := by
  linarith only [(abs_le.mp (small_reading F hs σ)).1]

theorem factors_pos (J : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (hs : |t| ≤ 1 / (2 * ‖F‖ + 1)) (σ : SpinConfiguration N) :
    0 < factors J F (fun _ => t) σ := by
  rw [factors_apply]
  exact Finset.prod_pos fun _ _ => factor_pos F hs _

theorem factors_log_lower (F : C(SpinConfiguration N, ℝ)) (J : Finset Site)
    (hJ : ∀ x ∈ J, x k = 0) (ht : ∀ x : Site, x k = 0 → translate x μ = μ)
    (hs : |t| ≤ 1 / (2 * ‖F‖ + 1)) :
    (J.card : ℝ) * (t * (∫ σ, F σ ∂μ.toMeasure) - 2 * ‖F‖^2 * t^2) ≤
      ∫ σ, Real.log (factors J F (fun _ => t) σ) ∂μ.toMeasure := by
  have hlog (x : Site) := Lateral.integral_log_lower μ.toMeasure
    (f := fun σ => F (shift x σ)) (M := ‖F‖)
    (F.continuous.comp (continuous_shift x)).measurable
    (fun σ => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (shift x σ))
    (fun σ => small_reading F hs (shift x σ))
  have he (σ : SpinConfiguration N) : Real.log (factors J F (fun _ => t) σ) =
      ∑ x ∈ J, Real.log (1 + t * F (shift x σ)) := by
    rw [factors_apply, Real.log_prod (fun x _ => (factor_pos F hs (shift x σ)).ne')]
  simp_rw [he]
  rw [integral_finsetSum J (fun x _ => (hlog x).1)]
  calc
    _ = ∑ _x ∈ J, (t * (∫ σ, F σ ∂μ.toMeasure) - 2 * ‖F‖^2 * t^2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => ?_
      have h := (hlog x).2
      rwa [← integral_translate x μ F.continuous, ht x (hJ x hx)] at h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
