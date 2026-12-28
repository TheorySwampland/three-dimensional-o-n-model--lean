module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Truth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Law
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith

/-! # Averaging the cost over the active magnetic history

A fresh posterior draw has the original spin marginal on the trial
support. The clipping term consequently depends only on that marginal,
regardless of which true spins were included in the history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open Magnetic

variable {ν : Channel.State} {U J P : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag}

theorem error_integral (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hs : j.2.1 ⊆ U) (k : ℕ) :
    Integrable (fun p => error (state ν X U J D A p) j k) (Magnetic.law ν X A) ∧
      (∫ p, error (state ν X U J D A p) j k ∂Magnetic.law ν X A) = error ν j k := by
  let f (σ : Channel.Field) := (4 * ‖Relay.reading j.2.1 j.2.2 σ‖)^(2*(k+1))
  have hf : Continuous f :=
    (continuous_const.mul (Relay.continuous_reading _ _).norm).pow _
  have hu : On U D A (fun p => f p.1.1) := by
    intro p q h _ _
    dsimp only [f]
    rw [Relay.reading_congr (F := j.2.1) (σ := p.1.1) (τ := q.1.1)
      (fun i hi => h i (hs hi)) j.2.2]
  have hm : MeasurePreserving (fun p : Sample => p.1.1) (Magnetic.law ν X A) ν.toMeasure :=
    (White.spin_law X ν).comp (Magnetic.marginal ν X A)
  have hi : Integrable (fun p : Sample => f p.1.1) (Magnetic.law ν X A) :=
    hm.integrable_comp_of_integrable (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨ht,he⟩ := Shell.Fisher.sample_integral X hν hj hd ha
    (hf.measurable.comp measurable_fst.fst) hu hi
  refine ⟨ht,he.trans ?_⟩
  have h := integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at h
  exact h.symm

theorem abs_mean (μ : Channel.State) (x : Site) (i : Fin 2) :
    |mean μ x i| ≤ 1 := by
  rw [mean,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  refine ae_of_all _ fun σ => ?_
  simpa only [Channel.signal,norm_eq_of_mem_sphere] using PiLp.norm_apply_le (σ x).val i

theorem mean_measurable (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (x : Site) (i : Fin 2) :
    Measurable fun p => mean (state ν X U J D A p) x i :=
  (signal_continuous x i).stronglyMeasurable
    |>.integral_kernel (κ := stateKernel ν X U J D A) |>.measurable

theorem integrable_difference (ν : Channel.State) (X : ℝ) (U P J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (x : Site) (i : Fin 2) :
    Integrable (fun p => (mean (state ν X U P D A p) x i -
      mean (state ν X U J D A p) x i)^2) (Magnetic.law ν X A) := by
  have hm := ((mean_measurable ν X U P D A x i).sub
    (mean_measurable ν X U J D A x i)).pow_const 2
  apply Integrable.of_bound hm.aestronglyMeasurable (2^2)
  refine ae_of_all _ fun p => ?_
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (by linarith only [abs_mean (state ν X U P D A p) x i,
      abs_mean (state ν X U J D A p) x i])) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end
