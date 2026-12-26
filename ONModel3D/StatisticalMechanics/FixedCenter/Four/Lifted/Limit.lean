module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Scene

/-! Remove a bounded cutoff from the measured gain. Second moments of
the tilts control the products with the log tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def clipped (n : ℕ) (x : ℝ) : ℝ := min (max x 0) (n : ℝ)

theorem measurable_clipped (n : ℕ) : Measurable (clipped n) :=
  (measurable_id.max measurable_const).min measurable_const

theorem clipped_nonneg (n : ℕ) (x : ℝ) : 0 ≤ clipped n x :=
  le_min (le_max_right _ _) (Nat.cast_nonneg _)

theorem clipped_le (n : ℕ) (x : ℝ) : |clipped n x| ≤ n := by
  rw [abs_of_nonneg (clipped_nonneg _ _)]
  exact min_le_right _ _

theorem clipped_limit {Y F : X → ℝ} (hY : Measurable Y) (hF : Measurable F)
    (hp : ∀ x, 0 ≤ F x) (hi : Integrable (fun x => Y x * F x) μ) :
    Tendsto (fun n => ∫ x, Y x * clipped n (F x) ∂μ) atTop
      (𝓝 (∫ x, Y x * F x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖Y x * F x‖)
    (fun n => (hY.mul ((measurable_clipped n).comp hF)).aestronglyMeasurable)
    hi.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [norm_mul, norm_mul, Real.norm_of_nonneg (clipped_nonneg _ _), Real.norm_of_nonneg (hp x)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [clipped, max_eq_left (hp x)]
    exact min_le_left _ _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F x))] with n hn
    rw [clipped, max_eq_left (hp x), min_eq_left hn]

theorem integrable_score_mul {Y F : X → ℝ} (hY : Measurable Y) (hF : Measurable F)
    (hy : ∀ x, 0 ≤ Y x) (hf : ∀ x, 0 ≤ F x)
    (hi : Integrable (fun x => Y x ^ 2) μ)
    (he : Integrable (fun x => Real.exp (F x) ^ 2) μ) :
    Integrable (fun x => Y x * F x) μ := by
  refine (hi.add he).mono' (hY.mul hF).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hy x) (hf x)), Pi.add_apply]
  have hl : F x ≤ Real.exp (F x) := by linarith only [Real.add_one_le_exp (F x)]
  refine (mul_le_mul_of_nonneg_left hl (hy x)).trans ?_
  nlinarith only [sq_nonneg (Y x - Real.exp (F x)), sq_nonneg (Y x),
    sq_nonneg (Real.exp (F x))]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
