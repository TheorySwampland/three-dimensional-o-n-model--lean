module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The first holding interval of a current with a real exponential
bias on directed arrows. A single arrow removal extracts exactly one
exponential and one ordinary jump rate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open Filter MeasureTheory StatisticalMechanics PhaseDiagram XY XY.Current
open FixedCenter.Five.Angular (bias)
open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype E] [Fintype I] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E) (b : E → ℝ) {q : I → ℝ}

theorem displaced_integral (hq : 0 ≤ q) (a x y : I) :
    HasSum (fun m => factor b m *
      (term g q (Pi.single x 1) (Pi.single y 1) m * q a /
        ((choices g (Pi.single y 1) m a : ℝ) + 1)))
      (∫ t in (0 : ℝ)..q a, displaced g b (Function.update q a t) x y) := by
  have ha : 0 ≤ q a := hq a
  simp_rw [← integral_term g q (Pi.single x 1) (Pi.single y 1) a,
    ← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ha]
  refine hasSum_integral_of_dominated_convergence
    (fun m _ => factor b m * term g q (Pi.single x 1) (Pi.single y 1) m)
    (fun m => (continuous_const.mul
      ((continuous_term g _ _ m).comp (continuous_section q a))).aestronglyMeasurable) ?_
    (Eventually.of_forall fun _ => (displaced_series g b hq x y).summable)
    (integrable_const _) ?_
  · intro m
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hu := update_nonneg hq a ht.1.le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (factor_pos _ _).le
      (term_nonneg g hu _ _ _))]
    exact mul_le_mul_of_nonneg_left (term_mono g hu (update_le q a ht.2) _ _ _)
      (factor_pos _ _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact displaced_series g b (update_nonneg hq a ht.1.le) x y

theorem displaced_arrow (hq : 0 ≤ q) (a y : I) (d : Arrow E) (hd : g.tail d = a) :
    HasSum (fun m => factor b m * ((m d : ℝ) * share g q 0 (Pi.single y 1) a m))
      (rate g.coupling d * Real.exp (bias b d) *
        ∫ t in (0 : ℝ)..q a, displaced g b (Function.update q a t) (g.head d) y) := by
  classical
  subst a
  let add : (Arrow E → ℕ) → (Arrow E → ℕ) := fun m => m + Pi.single d 1
  have hi : Function.Injective add := fun _ _ h => add_right_cancel h
  apply (hi.hasSum_iff ?_).mp
  · refine ((displaced_integral g b hq (g.tail d) (g.head d) y).mul_left _).congr_fun ?_
    intro m
    dsimp only [Function.comp_apply,add]
    rw [factor_succ,share_arrow,zero_add]
    ring
  · intro m hm
    have hz : m d = 0 := by
      by_contra h
      exact hm ⟨m - Pi.single d 1,restore_single h⟩
    rw [hz,Nat.cast_zero,zero_mul,mul_zero]

/-- There is no direct terminal label at the initial vertex when a ≠ y. -/
theorem displaced_step (hq : 0 ≤ q) {a y : I} (hay : a ≠ y) :
    displaced g b q a y = ∑ d with g.tail d = a,
      rate g.coupling d * Real.exp (bias b d) *
        ∫ t in (0 : ℝ)..q a, displaced g b (Function.update q a t) (g.head d) y := by
  have hs := hasSum_sum (s := Finset.univ.filter fun d => g.tail d = a) fun d hd =>
    displaced_arrow g b hq a y d (Finset.mem_filter.mp hd).2
  refine (displaced_series g b hq a y).unique (hs.congr_fun fun m => ?_)
  have h := allocate g q 0 (Pi.single y 1) a m
  rw [zero_add,Pi.single_eq_of_ne hay,Nat.cast_zero,zero_mul,zero_add] at h
  rw [h,Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
