module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Bounded weights of the pilot law of one row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget

open Scaling Scaling.Equator Scaling.Equator.Window
open Scaling.Equator.Window.Ramp Scaling.Equator.Window.Ramp.Budget

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian
open LayerBridge.Exterior (read continuous_read)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U V : Finset Site} {B : ℝ}

variable (β) in
def actual (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site)
    (σ : SpinConfiguration 2) := windowDensity 2 U (β, ν) (LayerBridge.Exterior.read U σ)

theorem positive (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site)
    (σ : SpinConfiguration 2) : 0 < actual β ν U σ := windowDensity_pos _ _ _

theorem continuous_actual (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site) :
    Continuous (actual β ν U) := (windowDensity 2 U _).continuous.comp (LayerBridge.Exterior.continuous_read _)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.White

open Scaling Scaling.Equator Scaling.Equator.Window
open Scaling.Equator.Window.Ramp Scaling.Equator.Window.Ramp.White

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

variable (β) in
def weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Tag) (p : Sample) : ℝ :=
  Budget.actual β ν U p.1 * Real.exp (∑ j ∈ D, entry X j p)

variable (β) in
/-- Density on the specified coordinates against independent
reference spins and standard, unshifted Gaussian entries. -/
def density (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) (p : Sample) : ℝ :=
  ∫ η, weight β ν X U D (fill (U \ J) (p, η)) ∂reference 2 (U \ J)

variable {U J : Finset Site} {D : Finset Tag} {ν : Channel.State} {X : ℝ} {j : Tag}

theorem weight_on (ν : Channel.State) (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ U) :
    On U D (weight β ν X U D) := by
  intro x y ht hn
  have he : LayerBridge.Exterior.read U x.1 = LayerBridge.Exterior.read U y.1 := funext fun i => ht i i.property
  have hs : ∑ k ∈ D, entry X k x = ∑ k ∈ D, entry X k y := sum_congr rfl
    (fun k hk => entry_on (X := X) (ht _ (hd k hk)) (hn k hk))
  simp only [weight, Budget.actual, he, hs]

theorem weight_pos (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Tag) (p : Sample) :
    0 < weight β ν X U D p :=
  mul_pos (Budget.positive ν U p.1) (Real.exp_pos _)

theorem continuous_weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Tag) :
    Continuous (weight β ν X U D) :=
  ((Budget.continuous_actual ν U).comp continuous_fst).mul
    (continuous_finsetSum _ (fun j _ => continuous_entry X j)).rexp

theorem measurable_weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Tag) :
    Measurable (weight β ν X U D) :=
  ((Budget.continuous_actual ν U).measurable.comp measurable_fst).mul
    (Finset.measurable_fun_sum _ (fun j _ => measurable_entry X j)).exp

theorem measurable_density (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) :
    Measurable (density β ν X U J D) :=
  (((measurable_weight ν X U D).comp (measurable_fill (U \ J))).stronglyMeasurable.integral_prod_right'
    (ν := reference 2 (U \ J))).measurable

theorem fiber_integrable (ν : Channel.State) (X : ℝ) (U B : Finset Site) (D : Finset Tag)
    (p : Sample) :
    Integrable (fun η => weight β ν X U D (fill B (p, η))) (reference 2 B) := by
  have hf : Continuous fun η => fill B (p, η) :=
    (continuous_fill B p.1).prodMk (continuous_const (y := p.2))
  exact ((continuous_weight ν X U D).comp hf).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem density_on (ν : Channel.State) (X : ℝ) (J : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) : On J D (density β ν X U J D) := by
  intro x y ht hn
  refine integral_congr_ae (ae_of_all _ fun η => weight_on ν X hd _ _ ?_ hn)
  intro i hi
  by_cases h : i ∈ J
  · simp [fill, fillRegion, h, ht i h]
  · simp [fill, fillRegion, hi, h]

theorem density_control (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) :
    ∃ K : ℝ, ∀ p, 0 < density β ν X U J D p ∧
      |Real.log (density β ν X U J D p)| ≤ K + envelope X D p := by
  have hc := (Budget.continuous_actual (β := β) ν U).log (fun x => (Budget.positive (β := β) ν U x).ne')
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K, fun p => ?_⟩
  let L := K + envelope X D p
  have he (η : Pattern 2 (U \ J)) :
      |Real.log (weight β ν X U D (fill (U \ J) (p, η)))| ≤ L := by
    let w := fill (U \ J) (p, η)
    rw [weight, Real.log_mul (Budget.positive _ _ _).ne' (Real.exp_ne_zero _), Real.log_exp]
    have hk : |Real.log (Budget.actual β ν U w.1)| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact hK _ (Set.mem_univ _)
    exact (abs_add_le _ _).trans (add_le_add hk (envelope_bound X D w))
  have hm (η : Pattern 2 (U \ J)) : Real.exp (-L) ≤ weight β ν X U D (fill (U \ J) (p, η)) ∧
      weight β ν X U D (fill (U \ J) (p, η)) ≤ Real.exp L := by
    obtain ⟨hl, hr⟩ := abs_le.mp (he η)
    exact ⟨(Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log (weight_pos _ _ _ _ _)),
      (Real.exp_log (weight_pos _ _ _ _ _)).symm.trans_le (Real.exp_le_exp.mpr hr)⟩
  have hi := fiber_integrable (β := β) ν X U (U \ J) D p
  have hl : Real.exp (-L) ≤ density β ν X U J D p := by
    simpa only [integral_const, probReal_univ, one_smul, density] using
      integral_mono (integrable_const _) hi (fun η => (hm η).1)
  have hr : density β ν X U J D p ≤ Real.exp L := by
    simpa only [integral_const, probReal_univ, one_smul, density] using
      integral_mono hi (integrable_const _) (fun η => (hm η).2)
  have hp := (Real.exp_pos _).trans_le hl
  exact ⟨hp, abs_le.mpr ⟨(Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hl),
    (Real.log_le_log hp hr).trans_eq (Real.log_exp _)⟩⟩

theorem density_pos (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) (p : Sample) :
    0 < density β ν X U J D p := ((density_control ν X U J D).choose_spec p).1

theorem log_integrable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) :
    Integrable (fun p => Real.log (density β ν X U J D p)) (White.law ν X) := by
  obtain ⟨K, hK⟩ := density_control ν X U J D
  exact ((integrable_const K).add (integrable_envelope ν X D)).mono'
    (measurable_density ν X U J D).log.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hK p).2)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.White
end
