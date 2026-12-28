module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior.Noise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An information estimate for one white site. The posterior
and all normalizations are taken under the actual spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open scoped InnerProductSpace

open StatisticalMechanics.FixedCenter.Five

variable (ν : State) (i : Site) {t : ℝ}

def blend (t : ℝ) (p : Space) :=
  mixture ν i (Heat.post ν.toMeasure (signal i) t p.2) p.1

private theorem measurable_factor (t : ℝ) : Measurable fun q : Space × Field =>
    Real.exp (logRatio ν i q.1.1 q.2) * Heat.pdf t (signal i q.2) q.1.2 := by
  have ha : Measurable fun q : Space × Field => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hb : Measurable fun q : Space × Field => (q.2, q.1.2) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hs := (continuous_signal i).measurable
  have h := (((continuous_logRatio ν i).measurable.comp ha).exp).mul
    ((Heat.measurable_pdf hs t).comp hb)
  simpa only [Function.comp_def, Pi.mul_def] using h

theorem measurable_blend (ht : 0 < t) : Measurable (blend ν i t) := by
  have hs := (continuous_signal i).measurable
  have hp := measurable_factor ν i t
  have hd := (Heat.continuous_density ν.toMeasure hs t).measurable
  unfold blend mixture
  simp only [Heat.integral_post ν.toMeasure hs ht]
  exact ((hp.stronglyMeasurable.integral_prod_right' (ν := ν.toMeasure)).measurable.div
    (hd.comp measurable_snd)).log

theorem integrable_blend (ht : 0 < t) :
    Integrable (fun p => blend ν i t (data i t p)) (joint ν) := by
  obtain ⟨B, hB⟩ := mixture_bounded ν i
  apply Integrable.of_bound ((measurable_blend ν i ht).comp
      (measurable_data i t)).aestronglyMeasurable B
  apply ae_of_all
  intro p
  have := Heat.probability_post ν.toMeasure (continuous_signal i).measurable ht
    (data i t p).2
  exact hB _ (data i t p).1

def baseline (p : Space) : ℝ := marginalLog ν i p.1

theorem compare_sample (ht : 0 < t) (p : Space) :
    logRatio ν i p.1 p.1 - blend ν i t (data i t p) ≤
      12 * |betaChi| * (cost i t (data i t p) + mean ν i t (cost i t) p) +
      mean ν i t (baseline ν i) p - baseline ν i p := by
  let y := (data i t p).2
  let μ := Heat.post ν.toMeasure (signal i) t y
  have : IsProbabilityMeasure μ :=
    Heat.probability_post ν.toMeasure (continuous_signal i).measurable ht y
  have he : Continuous fun τ : Field => cost i t (τ, y) :=
    (continuous_cost i t).comp (continuous_id.prodMk (continuous_const (y := y)))
  exact compare ν i μ p.1 _ (he.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun τ => cost_compare i ht p.1 τ y)

/-- Under the joint law the two copies of the marginal log density
cancel, and the two quadratic costs have the same expectation. -/
theorem loss (ht : 0 < t) :
    (∫ σ, logRatio ν i σ σ ∂ν.toMeasure) -
      (∫ p, blend ν i t (data i t p) ∂joint ν) ≤ 72 * |betaChi| * t := by
  have he : Integrable (fun p : Space => logRatio ν i p.1 p.1) (joint ν) :=
    ((continuous_diagonal ν i).integrable_of_hasCompactSupport (.of_compactSpace _)).comp_fst _
  have hb : Integrable (baseline ν i) (joint ν) :=
    ((continuous_marginalLog ν i).integrable_of_hasCompactSupport (.of_compactSpace _)).comp_fst _
  obtain ⟨hc, ec⟩ := noise_cost ν i ht
  obtain ⟨hl, el⟩ := lift ν i ht (continuous_cost i t).measurable hc
  have hm : Measurable (baseline ν i) := (continuous_marginalLog ν i).measurable.comp measurable_fst
  obtain ⟨hh, eh⟩ := lift ν i ht hm hb
  have hx : Integrable (fun p => 12 * |betaChi| *
      (cost i t (data i t p) + mean ν i t (cost i t) p)) (joint ν) :=
    (hc.add hl).const_mul _
  have hy : Integrable (fun p => 12 * |betaChi| *
      (cost i t (data i t p) + mean ν i t (cost i t) p) +
      mean ν i t (baseline ν i) p) (joint ν) := hx.add hh
  have h := integral_mono (he.sub (integrable_blend ν i ht)) (hy.sub hb)
    (compare_sample ν i ht)
  simp only [Pi.sub_apply] at h
  rw [integral_sub he (integrable_blend ν i ht), integral_sub hy hb,
    integral_add hx hh, integral_const_mul, integral_add hc hl, el, ec, eh] at h
  have heq : (∫ p : Space, logRatio ν i p.1 p.1 ∂joint ν) =
      ∫ σ, logRatio ν i σ σ ∂ν.toMeasure := by
    rw [joint, integral_fun_fst (fun σ => logRatio ν i σ σ), probReal_univ, one_smul]
  rw [heq] at h
  have hb' : (fun p => baseline ν i (data i t p)) = baseline ν i := rfl
  rw [hb'] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel
end
