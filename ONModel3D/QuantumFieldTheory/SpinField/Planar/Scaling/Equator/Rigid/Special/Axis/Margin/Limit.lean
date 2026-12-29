module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Window
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Shrinking the spatial window gives convergence in the joint spectral Hilbert space
and convergence of the first energy moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory
open Critical.Rotation (EnergyPoint)
open Poisson (transform)
open scoped ContDiff Topology

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ} {g : ℝ → ℝ}

def smearedTransform (g : ℝ → ℝ) (n : ℕ) (z : EnergyPoint) : ℂ :=
  transform g z.1 * spatialFactor n z

theorem joint_transform_memLp (hσ : σ.map Prod.fst = τ) (hq : 0 < q)
    (h : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    MemLp (fun z => transform g z.1) 2 σ := by
  have hLp := transform_memLp hq h hg hc
  rw [← hσ] at hLp
  exact hLp.comp_of_map measurable_fst.aemeasurable

private theorem norm_smearedTransform_le (g : ℝ → ℝ) (n : ℕ) (z : EnergyPoint) :
    ‖smearedTransform g n z‖ ≤ ‖transform g z.1‖ := by
  rw [smearedTransform, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_spatialFactor_le n z)

private theorem smearedTransform_pointwise (g : ℝ → ℝ) (z : EnergyPoint) :
    Tendsto (fun n => smearedTransform g n z) atTop (𝓝 (transform g z.1)) := by
  simpa only [smearedTransform, mul_one] using
    tendsto_const_nhds.mul (spatialFactor_tendsto z)

theorem smearedTransform_memLp (h : MemLp (fun z => transform g z.1) 2 σ) (n : ℕ) :
    MemLp (smearedTransform g n) 2 σ :=
  h.mono (h.aestronglyMeasurable.mul (measurable_spatialFactor n).aestronglyMeasurable)
    (.of_forall (norm_smearedTransform_le g n))

theorem smearedTransform_tendsto (h : MemLp (fun z => transform g z.1) 2 σ) :
    Tendsto (fun n => (smearedTransform_memLp h n).toLp (smearedTransform g n)) atTop
      (𝓝 (h.toLp (fun z => transform g z.1))) := by
  let f : EnergyPoint → ℂ := fun z => transform g z.1
  let F (n : ℕ) := (smearedTransform_memLp h n).toLp (smearedTransform g n)
  let v := h.toLp f
  have hdist (n : ℕ) : dist (F n) v = Real.sqrt (∫ z, ‖smearedTransform g n z - f z‖ ^ 2 ∂σ) := by
    rw [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) (F n - v) (F n - v))]
    refine congrArg Real.sqrt (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (F n) v, (smearedTransform_memLp h n).coeFn_toLp,
      h.coeFn_toLp] with z hd hF hv
    change F n z = smearedTransform g n z at hF
    change v z = f z at hv
    rw [hd, Pi.sub_apply, hF, hv, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hlim : Tendsto (fun n => ∫ z, ‖smearedTransform g n z - f z‖ ^ 2 ∂σ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := σ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun z => (2 : ℝ) ^ 2 * ‖f z‖ ^ 2)
      (fun n => (((smearedTransform_memLp h n).aestronglyMeasurable.sub
        h.aestronglyMeasurable).norm).pow _)
      ((h.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _)
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      calc
        _ ≤ ‖smearedTransform g n z‖ + ‖f z‖ := norm_sub_le _ _
        _ ≤ ‖f z‖ + ‖f z‖ := add_le_add_left (norm_smearedTransform_le g n z) _
        _ = _ := (two_mul _).symm
    · simpa [f] using ((smearedTransform_pointwise g z).sub
        (tendsto_const_nhds (x := transform g z.1))).norm.pow 2
  change Tendsto F atTop (𝓝 v)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [hdist]
  simpa only [Real.sqrt_zero] using hlim.sqrt

theorem smearedEnergy_tendsto (hσ : σ.map Prod.fst = τ) (hq : 0 < q)
    (h : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∀ n, Integrable (fun z => z.1 * ‖smearedTransform g n z‖ ^ 2) σ) ∧
      Tendsto (fun n => ∫ z, z.1 * ‖smearedTransform g n z‖ ^ 2 ∂σ) atTop
        (𝓝 (∫ x, x * ‖transform g x‖ ^ 2 ∂τ)) := by
  obtain ⟨_, hi, he⟩ := window_energy hσ hq h hg hc
  have hLp := joint_transform_memLp hσ hq h hg hc
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun z => z.1 * ‖smearedTransform g n z‖ ^ 2) σ :=
    measurable_fst.aestronglyMeasurable.mul ((smearedTransform_memLp hLp n).aestronglyMeasurable.norm.pow _)
  have hbound (n : ℕ) : ∀ᵐ z ∂σ,
      ‖z.1 * ‖smearedTransform g n z‖ ^ 2‖ ≤ ‖z.1 * ‖transform g z.1‖ ^ 2‖ := by
    filter_upwards with z
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_smearedTransform_le g n z) _) (norm_nonneg _)
  refine ⟨fun n => hi.norm.mono' (hmeas n) (hbound n), ?_⟩
  rw [← he]
  exact tendsto_integral_of_dominated_convergence _ hmeas hi.norm hbound
    (.of_forall fun z => tendsto_const_nhds.mul ((smearedTransform_pointwise g z).norm.pow 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
