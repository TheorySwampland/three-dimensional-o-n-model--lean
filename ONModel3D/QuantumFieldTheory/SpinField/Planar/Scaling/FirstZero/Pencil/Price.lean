module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Price.Ball
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Increment
import Mathlib.MeasureTheory.Integral.Prod

/-! The fixed window has a bounded potential. Its supremum controls
the singularity in the unit ball, and its integral controls the tail.
Integration against the other window then costs only its mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Critical.Interaction Collision MeasureTheory QFTInfra.Foundation Metric

variable {μ : FieldLaw 2} {Δ : ℝ} {f g : RealTest}

theorem potential_le (hd : 0 < Δ) (hd' : Δ < 3/2) (hg : Window g) (x : Point 2) :
    Integrable (fun y => powerKernel Δ x y * g y) ∧
    (∫ y, powerKernel Δ x y * g y) ≤ (∫ y, g y) +
      sSup (Set.range fun y => |g y|) * ∫ u in closedBall (0 : Point 2) 1, radius u ^ (-2 * Δ) := by
  let B := sSup (Set.range fun y => |g y|)
  let K := (closedBall x 1).indicator (powerKernel Δ x)
  have hi : Integrable K :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (kernel_ball_integrable hd hd' x 1)
  have he (y : Point 2) : powerKernel Δ x y * g y ≤ g y + B * K y := by
    dsimp only [K]
    by_cases hy : y ∈ closedBall x 1
    · rw [Set.indicator_of_mem hy, mul_comm B]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (sup_bound g y))
        (kernel_nonneg _ _ _)).trans (le_add_of_nonneg_left (hg.2 y))
    rw [Set.indicator_of_notMem hy, mul_zero, add_zero]
    have hdxy : 1 ≤ ‖x-y‖ := by
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hy
      exact (not_le.mp hy).le
    exact mul_le_of_le_one_left (hg.2 y) (Real.rpow_le_one_of_one_le_of_nonpos
      (hdxy.trans (norm_le_radius _)) (by linarith only [hd]))
  have hu : Integrable (fun y => powerKernel Δ x y * g y) := by
    refine (g.integrable.add (hi.const_mul B)).mono'
      (Measurable.aestronglyMeasurable (by unfold powerKernel radius; fun_prop))
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg _ _ _) (hg.2 _))]
    exact he y
  refine ⟨hu, (integral_mono hu (g.integrable.add (hi.const_mul B)) he).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add g.integrable (hi.const_mul B), integral_const_mul]
  unfold K
  rw [integral_indicator measurableSet_closedBall, kernel_ball_integral]

theorem potential_bound (hd : 0 < Δ) (hd' : Δ < 3/2) (hg : Window g) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Point 2, (∫ y, powerKernel Δ x y * g y) ≤ C :=
  ⟨max 1 _, zero_lt_one.trans_le (le_max_left _ _),
    fun x => (potential_le hd hd' hg x).2.trans (le_max_right _ _)⟩

theorem price_integral (hu : UnitCovariance μ Δ) (hf : Window f) (hg : Window g) :
    price μ f g = ∫ u : Point 2 × Point 2, powerKernel Δ u.1 u.2 * f u.1 * g u.2 := by
  rw [price, moment_singleton, (hu f g).2, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (integral_nonneg fun u =>
    mul_nonneg (mul_nonneg (kernel_nonneg _ _ _) (hf.2 u.1)) (hg.2 u.2))

theorem price_bound (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2)
    {g : RealTest} (hg : Window g) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : RealTest, Window f → price μ f g ≤ C * ∫ x, f x := by
  obtain ⟨C,hC,hb⟩ := potential_bound hd hd' hg
  refine ⟨C,hC,fun f hf => ?_⟩
  have hi := (hu f g).1
  rw [price_integral hu hf hg, ← integral_const_mul]
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_mono hi.integral_prod_left (f.integrable.const_mul C) fun x => ?_
  simp only [mul_right_comm _ (f x), integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hb x) (hf.2 x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
