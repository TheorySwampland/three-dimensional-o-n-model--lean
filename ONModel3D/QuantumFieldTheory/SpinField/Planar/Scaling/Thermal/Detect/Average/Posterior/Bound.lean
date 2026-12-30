module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Posterior.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Posterior.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! An information estimate for one white site, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Channel

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Channel

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open scoped InnerProductSpace

open StatisticalMechanics.FixedCenter.Five

variable (ν : State) (i : Site) {t : ℝ}

variable (β) in
def blend (t : ℝ) (p : Space) :=
  mixture β ν i (Heat.post ν.toMeasure (signal i) t p.2) p.1

private theorem measurable_factor (t : ℝ) : Measurable fun q : Space × Channel.Field =>
    Real.exp (logRatio β ν i q.1.1 q.2) * Heat.pdf t (signal i q.2) q.1.2 := by
  have ha : Measurable fun q : Space × Channel.Field => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hb : Measurable fun q : Space × Channel.Field => (q.2, q.1.2) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hs := (continuous_signal i).measurable
  have h := ((((continuous_logRatio (β := β)) ν i).measurable.comp ha).exp).mul
    ((Heat.measurable_pdf hs t).comp hb)
  simpa only [Function.comp_def, Pi.mul_def] using h

theorem measurable_blend (ht : 0 < t) : Measurable (blend β ν i t) := by
  have hs := (continuous_signal i).measurable
  have hp := (measurable_factor (β := β)) ν i t
  have hd := (Heat.continuous_density ν.toMeasure hs t).measurable
  unfold blend mixture
  simp only [Heat.integral_post ν.toMeasure hs ht]
  exact ((hp.stronglyMeasurable.integral_prod_right' (ν := ν.toMeasure)).measurable.div
    (hd.comp measurable_snd)).log

theorem integrable_blend (ht : 0 < t) :
    Integrable (fun p => blend β ν i t (data i t p)) (joint ν) := by
  obtain ⟨B, hB⟩ := mixture_bounded ν i
  apply Integrable.of_bound ((measurable_blend ν i ht).comp
      (measurable_data i t)).aestronglyMeasurable B
  apply ae_of_all
  intro p
  have := Heat.probability_post ν.toMeasure (continuous_signal i).measurable ht
    (data i t p).2
  exact hB _ (data i t p).1

variable (β) in
def baseline (p : Space) : ℝ := marginalLog β ν i p.1

theorem compare_sample (ht : 0 < t) (p : Space) :
    logRatio β ν i p.1 p.1 - blend β ν i t (data i t p) ≤
      12 * |β| * (cost i t (data i t p) + mean ν i t (cost i t) p) +
      mean ν i t (baseline β ν i) p - baseline β ν i p := by
  let y := (data i t p).2
  let μ := Heat.post ν.toMeasure (signal i) t y
  have : IsProbabilityMeasure μ :=
    Heat.probability_post ν.toMeasure (continuous_signal i).measurable ht y
  have he : Continuous fun τ : Channel.Field => cost i t (τ, y) :=
    (continuous_cost i t).comp (continuous_id.prodMk (continuous_const (y := y)))
  exact compare ν i μ p.1 _ (he.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun τ => cost_compare i ht p.1 τ y)

/-- Under the joint law the two copies of the marginal log density
cancel, and the two quadratic costs have the same expectation. -/
theorem loss (ht : 0 < t) :
    (∫ σ, logRatio β ν i σ σ ∂ν.toMeasure) -
      (∫ p, blend β ν i t (data i t p) ∂joint ν) ≤ 72 * |β| * t := by
  have he : Integrable (fun p : Space => logRatio β ν i p.1 p.1) (joint ν) :=
    ((continuous_diagonal ν i).integrable_of_hasCompactSupport (.of_compactSpace _)).comp_fst _
  have hb : Integrable (baseline β ν i) (joint ν) :=
    ((continuous_marginalLog ν i).integrable_of_hasCompactSupport (.of_compactSpace _)).comp_fst _
  obtain ⟨hc, ec⟩ := noise_cost ν i ht
  obtain ⟨hl, el⟩ := lift ν i ht (continuous_cost i t).measurable hc
  have hm : Measurable (baseline β ν i) := (continuous_marginalLog ν i).measurable.comp measurable_fst
  obtain ⟨hh, eh⟩ := lift ν i ht hm hb
  have hx : Integrable (fun p => 12 * |β| *
      (cost i t (data i t p) + mean ν i t (cost i t) p)) (joint ν) :=
    (hc.add hl).const_mul _
  have hy : Integrable (fun p => 12 * |β| *
      (cost i t (data i t p) + mean ν i t (cost i t) p) +
      mean ν i t (baseline β ν i) p) (joint ν) := hx.add hh
  have h := integral_mono (he.sub (integrable_blend ν i ht)) (hy.sub hb)
    (compare_sample ν i ht)
  simp only [Pi.sub_apply] at h
  rw [integral_sub he (integrable_blend ν i ht), integral_sub hy hb,
    integral_add hx hh, integral_const_mul, integral_add hc hl, el, ec, eh] at h
  have heq : (∫ p : Space, logRatio β ν i p.1 p.1 ∂joint ν) =
      ∫ σ, logRatio β ν i σ σ ∂ν.toMeasure := by
    rw [joint, integral_fun_fst (fun σ => logRatio β ν i σ σ), probReal_univ, one_smul]
  rw [heq] at h
  have hb' : (fun p => baseline β ν i (data i t p)) = baseline β ν i := rfl
  rw [hb'] at h
  linarith only [h]

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Channel
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.White

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.White

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

variable {ν : Channel.State} {X : ℝ} {i : Site}

private theorem lift_integral {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} {g : A → B} (hg : MeasurePreserving g P Q)
    {f : B → ℝ} (hf : Measurable f) :
    (∫ p, f (g p) ∂P) = ∫ x, f x ∂Q :=
  (integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [hg.map_eq])

theorem integral_blend (ν : Channel.State) (X : ℝ) (j : Tag) {t : ℝ}
    (ht : 0 < t) (ha : t * Real.sqrt (j.2 / X) = 1) :
    (∫ p, Channel.blend β ν j.1 t (Channel.data j.1 t p) ∂Channel.joint ν) =
      ∫ p, Channel.blend β ν j.1 t (p.1, t • p.2 j) ∂White.law ν X := by
  have hp : MeasurePreserving (fun p : Sample => (p.1,p.2 j)) (ν.toMeasure.prod noise)
      (Channel.joint ν) :=
    (MeasurePreserving.id _).prod
      (measurePreserving_eval_infinitePi (fun _ : Tag => Heat.noise (Fin 2)) j)
  have hm := (Channel.measurable_blend (β := β)) ν j.1 ht
  have hs : Measurable (fun p : Channel.Space => Channel.blend β ν j.1 t (Channel.data j.1 t p)) :=
    hm.comp (Channel.measurable_data j.1 t)
  have hn : Measurable (fun p : Sample => Channel.blend β ν j.1 t (p.1,t • p.2 j)) :=
    hm.comp (measurable_fst.prodMk (((measurable_pi_apply j).comp measurable_snd).const_smul t))
  rw [← lift_integral hp hs, ← lift_integral (preserving ν X) hn]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [Channel.data, Heat.read, record, signal, smul_add, smul_smul, ha, one_smul]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.White
end
