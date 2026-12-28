module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! First moments on the free cube suffice on separated mirrors.
Fatou's lemma gives integrability of the product before taking the signed limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics Construction
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {r s : ℕ} {C : ℝ}

private theorem truncated_abs_le (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 < C)
    (hw : WallGate.Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hX : Measurable X) (hi : Integrable X (freeCube r).toMeasure)
    (hS : DependsOn X (box r : Set Site)) (hs : 8 * r < s) (j : ℕ) :
    (∫ σ, ‖orbitCut X j σ * orbitCut X j (σ ∘ axisReflection 2 (2 * s))‖ ∂ν.toMeasure)
      ≤ (C * ∫ σ, |X σ| ∂(freeCube r).toMeasure) ^ 2 := by
  let Y := fun σ => |orbitCut X j σ|
  have hb : IsBoundedObservable Y := (orbitCut_bounded hX j).abs
  have hd : DependsOn Y (box r : Set Site) :=
    fun _ _ h => congrArg abs (orbitCut_dependsOn hS j h)
  have ht := mirror_le_prediction_bounded hν hr hC hw hb hd hs
  have hp : prediction Y r ≤ ∫ σ, |X σ| ∂(freeCube r).toMeasure := by
    refine (prediction_le_integral hr hb.1 (hb.integrable _)).trans
      (integral_mono (hb.integrable _).abs hi.abs ?_)
    intro σ
    exact (abs_abs _).le.trans (orbitCut_bound X j σ).1
  have h0 : 0 ≤ ∫ σ, Y σ * Y (σ ∘ axisReflection 2 (2 * s)) ∂ν.toMeasure :=
    integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hh := pow_le_pow_left₀ (mirror_nonneg ν Y s) (ht.trans
    (mul_le_mul_of_nonneg_left hp hC.le)) 2
  erw [mirror, Real.sq_sqrt h0] at hh
  simpa only [Real.norm_eq_abs, abs_mul, Y] using hh

theorem integrable_mirror_product (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 < C)
    (hw : WallGate.Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hX : Measurable X) (hi : Integrable X (freeCube r).toMeasure)
    (hS : DependsOn X (box r : Set Site)) (hs : 8 * r < s) :
    Integrable (fun σ => X σ * X (σ ∘ axisReflection 2 (2 * s))) ν.toMeasure := by
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (2 * s)
  let Y (j : ℕ) := fun σ => orbitCut X j σ * orbitCut X j (θ σ)
  let B := (C * ∫ σ, |X σ| ∂(freeCube r).toMeasure) ^ 2
  have hm : Measurable θ := Measurable.of_eval fun _ => measurable_pi_apply _
  have hb (j) : IsBoundedObservable (Y j) :=
    (orbitCut_bounded hX j).mul ((orbitCut_bounded hX j).reindex _)
  have ht : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun j => Y j σ) atTop (𝓝 (X σ * X (θ σ))) := by
    filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [orbitCut_eventually X σ, orbitCut_eventually X (θ σ)] with j h₁ h₂
    exact congrArg₂ (· * ·) h₁.symm h₂.symm
  refine ⟨(hX.mul (hX.comp hm)).aestronglyMeasurable, ?_⟩
  have hf := lintegral_liminf_le (μ := ν.toMeasure) (u := atTop)
    (f := fun j σ => ‖Y j σ‖ₑ) fun j => (hb j).1.eNorm
  have hg : (∫⁻ σ, ‖X σ * X (θ σ)‖ₑ ∂ν.toMeasure) ≤ ENNReal.ofReal B := by
    refine le_trans (lintegral_congr_ae ?_).le (hf.trans ?_)
    · filter_upwards [ht] with σ hσ using hσ.eNorm.liminf_eq.symm
    refine le_trans (b := liminf (fun _ : ℕ => ENNReal.ofReal B) atTop)
      (liminf_le_liminf ?_) (by simp)
    filter_upwards with j
    rw [← ofReal_integral_norm_eq_lintegral_eNorm ((hb j).integrable ν)]
    exact ENNReal.ofReal_le_ofReal (truncated_abs_le hν hr hC hw hX hi hS hs j)
  exact hg.trans_lt ENNReal.ofReal_lt_top

theorem tendsto_mirror_of_integrable (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 < C)
    (hw : WallGate.Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hX : Measurable X) (hi : Integrable X (freeCube r).toMeasure)
    (hS : DependsOn X (box r : Set Site)) (hs : 8 * r < s) :
    Tendsto (fun j => mirror ν (orbitCut X j) s) atTop (𝓝 (mirror ν X s)) := by
  have hd := integrable_mirror_product hν hr hC hw hX hi hS hs
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (2 * s)
  have hm : Measurable θ := Measurable.of_eval fun _ => measurable_pi_apply _
  unfold mirror
  apply Tendsto.sqrt
  refine tendsto_integral_of_dominated_convergence (fun σ => |X σ * X (θ σ)|) ?_ hd.abs ?_ ?_
  · intro j
    have hb := (orbitCut_bounded hX j).1
    exact (hb.mul (hb.comp hm)).aestronglyMeasurable
  · intro j
    filter_upwards with σ
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (orbitCut_bound _ _ _).1 (orbitCut_bound _ _ _).1
      (abs_nonneg _) (abs_nonneg _)
  · filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [orbitCut_eventually X σ, orbitCut_eventually X (θ σ)] with j h₁ h₂
    exact congrArg₂ (· * ·) h₁.symm h₂.symm

theorem mirror_le_prediction_first (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 < C)
    (hw : WallGate.Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hX : Measurable X) (hi : Integrable X (freeCube r).toMeasure)
    (hS : DependsOn X (box r : Set Site)) (hs : 8 * r < s) :
    mirror ν X s ≤ C * prediction X r := by
  have hp := tendsto_prediction_of_L1 hr hX hi (orbitCut_bounded hX) (orbitCut_L1 hX hi)
  refine le_of_tendsto_of_tendsto (tendsto_mirror_of_integrable hν hr hC hw hX hi hS hs)
    (hp.const_mul C) ?_
  exact .of_forall fun j => mirror_le_prediction_bounded hν hr hC hw
    (orbitCut_bounded hX j) (orbitCut_dependsOn hS j) hs

theorem mirror_first_of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ X, Measurable X → Integrable X ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8 * r < s → mirror ν X s ≤ C * prediction X r := by
  obtain ⟨C, hC, hw⟩ := WallGate.heatedPinning ht
  refine ⟨C, hC, ?_⟩
  intro r hr X hX hi hS s hs
  have hf := (integrable_iff_reference hX hS (freeCube_resamples hr le_rfl)).mpr
    ((integrable_iff_reference hX hS
      (resamplesWindow_of_gibbs (free_isGibbs hν) _)).mp hi)
  exact mirror_le_prediction_first hν hr hC (hw betaChi Threshold.betaChi_pos.le le_rfl r hr).1
    hX hf hS hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
