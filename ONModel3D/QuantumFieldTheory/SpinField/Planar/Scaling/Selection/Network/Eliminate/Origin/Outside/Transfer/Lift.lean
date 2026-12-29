module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Space
import Mathlib.Tactic.Linarith

/-! A normalized exterior conditional row embeds the retained vector
isometrically and commutes with matrices that preserve the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer

open Matrix Finset
open Scaling.Equator.Loop.Time.Light

variable {W X Z : Type} [Fintype W] [Fintype X]

def lift (z : W → Z) (q : Z → X → ℝ) (v : EuclideanSpace ℂ W) : Wave.Space W X :=
  Wave.embed (Matrix.of fun w x => v w * (Real.sqrt (q (z w) x) : ℂ))

theorem lift_norm (z : W → Z) (q : Z → X → ℝ)
    (hq : ∀ z x, 0 ≤ q z x) (hs : ∀ z, ∑ x, q z x = 1)
    (v : EuclideanSpace ℂ W) : ‖lift z q v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  change (∑ w, ∑ x, ‖v w * (Real.sqrt (q (z w) x) : ℂ)‖^2) = _
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hq _ _),← Finset.mul_sum,hs,mul_one]

omit [Fintype W] [Fintype X] in
theorem lift_sub (z : W → Z) (q : Z → X → ℝ) (u v : EuclideanSpace ℂ W) :
    lift z q (u-v) = lift z q u - lift z q v := by
  ext ⟨w,x⟩
  exact sub_mul _ _ _

theorem lift_dist (z : W → Z) (q : Z → X → ℝ)
    (hq : ∀ z x, 0 ≤ q z x) (hs : ∀ z, ∑ x, q z x = 1) (u v : EuclideanSpace ℂ W) :
    ‖lift z q u - lift z q v‖ = ‖u-v‖ := by
  rw [← lift_sub,lift_norm z q hq hs]

theorem lift_action [DecidableEq W] [DecidableEq X] (z : W → Z) (q : Z → X → ℝ)
    (M : Matrix W W ℂ) (hM : ∀ w v, z w ≠ z v → M w v = 0) (u : EuclideanSpace ℂ W) :
    Wave.rows X M (lift z q u) = lift z q (Matrix.toEuclideanCLM (𝕜 := ℂ) M u) := by
  rw [lift,Wave.rows_embed]
  ext ⟨w,x⟩
  change (∑ v, M w v * (u v * (Real.sqrt (q (z v) x) : ℂ))) =
    (∑ v, M w v * u v) * (Real.sqrt (q (z w) x) : ℂ)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : z w = z v
  · rw [← h,mul_assoc]
  · simp only [hM w v h,zero_mul]

variable {I : Type} [Fintype I]

/-- Square roots turn a finite nonnegative table into its amplitude vector. -/
def amplitude (a : I → ℝ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun i => (Real.sqrt (a i) : ℂ)

theorem amplitude_dist {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ‖amplitude a - amplitude b‖ ≤ √(∑ i, |a i-b i|) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Real.sq_sqrt (sum_nonneg fun _ _ => abs_nonneg _)]
  refine sum_le_sum fun i _ => ?_
  change ‖(Real.sqrt (a i) : ℂ) - (Real.sqrt (b i) : ℂ)‖^2 ≤ _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rcases le_total (a i) (b i) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [Real.sq_sqrt (ha i),Real.sq_sqrt (hb i),
      mul_nonneg (Real.sqrt_nonneg (a i)) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [Real.sq_sqrt (ha i),Real.sq_sqrt (hb i),
      mul_nonneg (Real.sqrt_nonneg (b i)) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer
end
