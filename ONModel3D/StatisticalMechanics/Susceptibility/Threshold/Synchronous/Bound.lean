module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Norm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Keep the normalization of the remote reading outside the mixed
moment estimate. The bound may depend on the window, but it uses only
the local moment of the projected insertion, its full-state counterpart,
the squared two-point sum, and one finite exponent for the remote test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
open scoped ENNReal

def contractionBound (B D : ℝ) (n : ℕ) : ℝ :=
  let t := ((4*n).factorial : ℝ)^2 * B^(4*n)
  2^n * (D+D+(t+t))

def secondBound (B C D : ℝ) (n : ℕ) : ℝ :=
  2 * (C * (contractionBound B D n)^((n:ℝ)⁻¹))

variable {β B C D H : ℝ} {n : ℕ} {X Y : Reading} {Λ : Finset Site} {A : Set Site}
  {I J : Type} [Fintype I] [Fintype J] {x : I → Site} {u : I → ℝ}
  {p : J → I × I} {q : J → XY.Charge Site} {a : J → ℝ}

theorem contraction_moment (hβ : 0 ≤ β) (hx : ∀ i, x i ∈ Λ)
    (hu : ∀ i, 0 ≤ u i) (hp : Function.Injective p)
    (hq : ∀ j, q j = XY.evaluation (x (p j).1) / XY.evaluation (x (p j).2))
    (ha : ∀ j, |a j| ≤ u (p j).1 * u (p j).2) (hb : bubble β x u ≤ B)
    (hloc : (∫ σ, |X σ|^(2*n) ∂(XY.freeLaw β Λ).toMeasure) ≤ D)
    (hfull : (∫ σ, |X σ|^(2*n) ∂(XY.freeState β).toMeasure) ≤ D) :
    (∫ σ, |contraction (XY.freeState β) X q a σ|^n ∂(XY.freeLaw β Λ).toMeasure) ≤
      contractionBound B D n := by
  have hw (b : Bool) :
      (∫ z, |pull (Wick.window b q a) z|^(4*n)
        ∂(XY.freeLaw β Λ).toMeasure.prod (XY.freeState β).toMeasure) ≤
          ((4*n).factorial : ℝ)^2 * B^(4*n) :=
    (window_even hβ (.inl rfl) hx hu hp hq ha b (4*n) ((by decide : Even 4).mul_right n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bubble_nonneg β x hu) hb _) (sq_nonneg _))
  have ht := hw true
  have hf := hw false
  rw [Wick.window_true] at ht
  rw [Wick.window_false] at hf
  exact (contraction_estimate (XY.freeLaw β Λ) (XY.freeState β) X q a n).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hloc hfull) (add_le_add ht hf))
      (pow_nonneg zero_le_two _))

/-- The denominator is the same in the hypothesis and conclusion.
No pointwise bound on individual terms in the synchronous window is used. -/
theorem second_le (hβ : 0 ≤ β) (hx : ∀ i, x i ∈ Λ)
    (hu : ∀ i, 0 ≤ u i) (hp : Function.Injective p)
    (hq : ∀ j, q j = XY.evaluation (x (p j).1) / XY.evaluation (x (p j).2))
    (ha : ∀ j, |a j| ≤ u (p j).1 * u (p j).2) (hb : bubble β x u ≤ B)
    (hn : 0 < n) (hc : 0 ≤ C) (hXS : DependsOn X A) (hxA : ∀ i, x i ∈ A)
    (hloc : (∫ σ, |X σ|^(2*n) ∂(XY.freeLaw β Λ).toMeasure) ≤ D)
    (hfull : (∫ σ, |X σ|^(2*n) ∂(XY.freeState β).toMeasure) ≤ D)
    (hremote : ∀ V : Reading, DependsOn V A →
      |cov (XY.freeState β) V Y / H| ≤ C * (eLpNorm V (n : ℝ≥0∞) (XY.freeLaw β Λ).toMeasure).toReal) :
    second (XY.freeState β) X Y q a / H ≤ secondBound B C D n := by
  let V := contraction (XY.freeState β) X q a
  have hv : DependsOn V A := by
    refine contraction_depends _ _ _ _ hXS fun j => ?_
    rw [hq]
    intro σ τ he
    exact congrArg₂ (· / ·) (he _ (hxA (p j).1)) (he _ (hxA (p j).2))
  have hm := contraction_moment hβ hx hu hp hq ha hb hloc hfull
  have hnorm : (eLpNorm V (n : ℝ≥0∞) (XY.freeLaw β Λ).toMeasure).toReal ≤
      (contractionBound B D n)^((n:ℝ)⁻¹) := by
    rw [toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal (by positivity)
      (ENNReal.natCast_ne_top n) V.continuous.aestronglyMeasurable,ENNReal.toReal_natCast]
    simp only [Real.rpow_natCast,Real.norm_eq_abs]
    exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hm (by positivity)
  rw [second_eq_cov,mul_div_assoc,secondBound]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((hremote V hv).trans (mul_le_mul_of_nonneg_left hnorm hc))) zero_le_two

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
