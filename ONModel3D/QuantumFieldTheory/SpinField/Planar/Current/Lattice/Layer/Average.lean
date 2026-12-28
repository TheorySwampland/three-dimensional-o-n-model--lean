module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Pair

/-!
# The averaged conditional covariance on a finite graph

Average the bound for fixed observed spins over the free state. The
signed form compares the correlation of two exponentials with the one
where the first exponential is replaced by its conditional mean.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram Set
open StatisticalMechanics.LeeYang (prior)
open NonGaussian.Bridge (vacuum vacuum_pos)
open NonGaussian.Bridge.Prediction
open NonGaussian.Bridge.Chain (variance variance_nonneg)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E) (S : Finset I) {h k : I → Fin 2 → ℝ}

/-- The absolute conditional covariance, averaged over the free state. -/
theorem defect_average (hh : ∀ i ∈ S, h i = 0) (hk : ∀ i ∈ S, k i = 0) {s : ℝ} (hs : 0 < s) :
    (∫ ξ, |defect g S h k ξ| ∂prior I 2) ≤
      vacuum g 1 * (s * cost g h k + 1 / s * cost g h k * crossing g S h k) := by
  have hV := vacuum_pos g 1
  have hX := crossing_nonneg g S h k
  have hc : Continuous fun σ : I → Spin 2 =>
      Real.exp (18 * (|plane h σ| + |plane k σ|)) :=
    Real.continuous_exp.comp (continuous_const.mul ((plane_cont h).abs.add (plane_cont k).abs))
  have h₂ := inner_cont g S (h := h) (k := k)
  have h₁ : Continuous fun ξ : I → Spin 2 =>
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |joint g S h k ξ u v| :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (ξ : I → Spin 2) u => ∫ v in (0 : ℝ)..1, |joint g S h k ξ u v|) h₂ 0 1
  have i₁ := ((moment_cont g S hc).integrable_of_hasCompactSupport (μ := prior I 2)
    (.of_compactSpace _)).const_mul s
  have i₂ := (h₁.integrable_of_hasCompactSupport (μ := prior I 2)
    (.of_compactSpace _)).const_mul (1 / (2 * s))
  have hm := integral_mono_of_nonneg (μ := prior I 2) (.of_forall fun ξ => abs_nonneg _)
    (i₁.add i₂) (.of_forall fun ξ => defect_le g S h k ξ hs)
  refine hm.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul, integral_moment g S hc]
  have hp := mul_le_mul_of_nonneg_left (price g h k) hs.le
  have hj := mul_le_mul_of_nonneg_left (joint_double g S hh hk)
    (by positivity : (0 : ℝ) ≤ 1 / (2 * s))
  have ht : top g h k ≤ cost g h k := by
    have hv := variance_nonneg g (w := size h + size k)
      (add_nonneg (size_nonneg h) (size_nonneg k)) 1
    have he := Real.exp_le_exp.mpr
      (by linarith : 4 * variance g (size h + size k) 1 ≤ 5184 * variance g (size h + size k) 1)
    rw [top, cost]
    linarith [Real.exp_pos (4 * variance g (size h + size k) 1)]
  have hq : 1 / (2 * s) * (top g h k / 2 * vacuum g 1 * crossing g S h k) ≤
      vacuum g 1 * (1 / s * cost g h k * crossing g S h k) := by
    have h₀ : 1 / (2 * s) * (top g h k / 2 * vacuum g 1 * crossing g S h k) =
        vacuum g 1 * (1 / s * (top g h k / 4) * crossing g S h k) := by
      field_simp
      ring
    rw [h₀]
    have ht₀ : top g h k / 4 ≤ cost g h k := by
      have : 0 < top g h k := by unfold top; positivity
      linarith
    gcongr
  calc _ ≤ _ := add_le_add hp (hj.trans hq)
    _ = _ := by ring

/-- Replace the first exponential by its conditional mean. -/
theorem mean_replace (hh : ∀ i ∈ S, h i = 0) (hk : ∀ i ∈ S, k i = 0) {s : ℝ} (hs : 0 < s) :
    |((∫ σ, Real.exp (plane h σ) * Real.exp (plane k σ) * density g 1 σ ∂prior I 2) -
        ∫ σ, mean g S (fun σ => Real.exp (plane h σ)) σ * Real.exp (plane k σ) *
          density g 1 σ ∂prior I 2) / vacuum g 1| ≤
      s * cost g h k + 1 / s * cost g h k * crossing g S h k := by
  have hV := vacuum_pos g 1
  have ch := Real.continuous_exp.comp (plane_cont h)
  have ck := Real.continuous_exp.comp (plane_cont k)
  have i₁ := (moment_cont g S (ch.mul ck)).integrable_of_hasCompactSupport (μ := prior I 2)
    (.of_compactSpace _)
  have i₂ := ((mean_cont g S ch).mul (moment_cont g S ck)).integrable_of_hasCompactSupport
    (μ := prior I 2) (.of_compactSpace _)
  have e₁ := integral_moment g S (ch.mul ck)
  have e₂ := integral_mean_mul g S ch ck
  have e₃ := integral_sub i₁ i₂
  rw [abs_div, abs_of_pos hV, div_le_iff₀ hV]
  refine le_trans (le_of_eq (congrArg abs ?_))
    (abs_integral_le_integral_abs.trans ((defect_average g S hh hk hs).trans_eq (mul_comm _ _)))
  exact (congrArg₂ (· - ·) e₁ e₂).symm.trans e₃.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
