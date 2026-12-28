module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Hessian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Energy

/-!
# The curvature test for the phase cost and its increment
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Filter MeasureTheory
open scoped Topology


theorem quadratic_upper {f g : ℝ → ℝ} {k C : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : g 0 = 0) (hk : HasDerivAt g k 0)
    (hC : k < C) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t - f 0 ≤ t^2 * C / 2 := by
  let F (t : ℝ) := f t - t^2 * C / 2
  have hd (t : ℝ) : HasDerivAt F (g t - t*C) t := by
    exact ((hf t).sub ((((hasDerivAt_id' t).pow 2).mul_const C).div_const 2)).congr_deriv
      (by norm_num; ring)
  have hs : deriv (deriv F) 0 = k - C := by
    rw [show deriv F = fun t => g t - t*C from funext fun t => (hd t).deriv]
    simpa only [one_mul] using! (hk.sub ((hasDerivAt_id' 0).mul_const C)).deriv
  have hn := isLocalMax_of_deriv_deriv_neg (f := F)
    (by rw [hs]; exact sub_neg.mpr hC) (by rw [(hd 0).deriv, hg]; ring) (hd 0).continuousAt
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), F t ≤ F 0 := hn
  filter_upwards [hm] with t ht
  dsimp only [F] at ht
  linarith only [ht]

open StatisticalMechanics PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}


variable {q : E → Charge I} {d B : E → ℝ} {C : ℝ}

theorem difference_of_curvature (h : curvature q B d - curvature q A d < C) :
    ∀ᶠ t in 𝓝 (0:ℝ), phi q A d t - phi q B d t ≤ t^2 * C / 2 := by
  have hd (t : ℝ) := (phi_deriv q A d t).sub (phi_deriv q B d t)
  have hk := (velocity_deriv q A d).sub (velocity_deriv q B d)
  simpa only [Pi.sub_apply, phi_zero, sub_self, sub_zero] using!
    quadratic_upper hd (by simp [velocity_zero]) hk (by linarith only [h] :
      -curvature q A d - -curvature q B d < C)

theorem energy_of_curvature_lt (h : curvature q A d < C) : Energy q A d C := by
  have hp (t : ℝ) : phi q A d t ≠ 0 :=
    (div_pos (XY.partition_pos _ _ _) (XY.partition_pos _ _ _)).ne'
  have hd (t : ℝ) := ((phi_deriv q A d t).log (hp t)).neg
  have hk := ((velocity_deriv q A d).div (phi_deriv q A d 0) (hp 0)).neg
  simp only [phi_zero, velocity_zero, zero_mul, mul_one, one_pow, sub_zero, div_one, neg_neg] at hk
  have hh := quadratic_upper hd (by simp [velocity_zero]) hk h
  filter_upwards [hh] with t ht
  simp only [Pi.neg_apply, phi, turn_zero, sub_self, neg_zero, sub_zero,
    Real.log_div (XY.partition_pos _ _ _).ne' (XY.partition_pos _ _ _).ne', neg_sub] at ht
  exact ht

theorem energy_of_curvature (hA : ∀ e, 0 ≤ A e) (h : curvature q A d ≤ C) :
    Energy q A d C := by
  refine Eventually.of_forall fun t => ?_
  have ht : Tendsto (fun D : ℝ => t^2 * D / 2) (𝓝[>] C) (𝓝 (t^2 * C / 2)) :=
    ((continuous_const.mul continuous_id).div_const _).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with D hD
  exact (energy_of_curvature_lt (h.trans_lt hD)).global hA t


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
