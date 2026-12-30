module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Layer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An information budget from product domination, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian
open LayerBridge.Exterior (read continuous_read)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U V : Finset Site} {B : ℝ}

theorem log_integrable (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site) :
    Integrable (fun σ => Real.log (actual β ν U σ)) ν.toMeasure :=
  ((continuous_actual (β := β) ν U).log (fun x => (positive (β := β) ν U x).ne')).integrable_of_hasCompactSupport
    (.of_compactSpace _)

namespace Density
open Scaling.Equator.Window.Ramp.Budget.Density

variable (p : Density U)

variable (β) in
def ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) (σ : SpinConfiguration 2) :=
  p.value σ / actual β ν U σ

theorem ratio_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (σ : SpinConfiguration 2) :
    0 < (Density.ratio β p) ν σ := div_pos (p.pos _) (positive (β := β) ν U σ)

theorem continuous_ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Continuous ((Density.ratio β p) ν) :=
  (p.f.continuous.comp (LayerBridge.Exterior.continuous_read U)).div (continuous_actual (β := β) ν U)
    (fun x => (positive (β := β) ν U x).ne')

theorem log_int (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Integrable (fun σ => Real.log ((Density.ratio β p) ν σ)) ν.toMeasure :=
  (((Density.continuous_ratio (β := β) p) ν).log fun σ => ((Density.ratio_pos (β := β) p) ν σ).ne').integrable_of_hasCompactSupport
    (.of_compactSpace _)

end Density

variable (β) in
/-- Product domination by the two comparison factors. -/
structure Split (ν : ProbabilityMeasure (SpinConfiguration 2)) (U V : Finset Site) (B : ℝ) where
  first : Density U
  second : Density V
  upper : ∀ σ, actual β ν (U ∪ V) σ ≤ Real.exp B * first.value σ * second.value σ

variable (β) in
def info (ν : ProbabilityMeasure (SpinConfiguration 2)) (U V : Finset Site)
    (σ : SpinConfiguration 2) :=
  Real.log (actual β ν (U ∪ V) σ) - Real.log (actual β ν U σ) - Real.log (actual β ν V σ)

theorem info_int (ν : ProbabilityMeasure (SpinConfiguration 2)) (U V : Finset Site) :
    Integrable (info β ν U V) ν.toMeasure :=
  ((log_integrable (β := β) ν _).sub (log_integrable (β := β) ν _)).sub (log_integrable (β := β) ν _)

theorem integral_info (ν : ProbabilityMeasure (SpinConfiguration 2)) (U V : Finset Site) :
    (∫ σ, info β ν U V σ ∂ν.toMeasure) = Displacement.Report.Layer.cmi β ν ∅ U V := by
  have h₀ : Displacement.Report.Layer.marginalEntropy β ν ∅ = 0 := by
    simp [Displacement.Report.Layer.marginalEntropy, windowDensity_apply, conditionalDensity, weight, incidentBonds]
  have hi : Integrable (fun σ => Real.log (actual β ν (U ∪ V) σ) - Real.log (actual β ν U σ))
      ν.toMeasure := (log_integrable (β := β) ν _).sub (log_integrable (β := β) ν _)
  unfold info
  rw [integral_sub hi (log_integrable (β := β) ν V), integral_sub (log_integrable (β := β) ν _) (log_integrable (β := β) ν U),
    Displacement.Report.Layer.cmi, h₀, empty_union, empty_union]
  unfold Displacement.Report.Layer.marginalEntropy actual
  ring

theorem Split.compare (h : Split β ν U V B) (σ : SpinConfiguration 2) :
    info β ν U V σ ≤ B + Real.log ((Density.ratio β h.first) ν σ) + Real.log ((Density.ratio β h.second) ν σ) := by
  have hp : 0 < h.first.value σ := h.first.pos _
  have hq : 0 < h.second.value σ := h.second.pos _
  have hi := Real.log_le_log (positive (β := β) ν (U ∪ V) σ) (h.upper σ)
  rw [Real.log_mul (mul_pos (Real.exp_pos _) hp).ne' hq.ne',
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hi
  unfold info Density.ratio
  rw [Real.log_div hp.ne' (positive (β := β) _ _ _).ne', Real.log_div hq.ne' (positive (β := β) _ _ _).ne']
  linarith only [hi]

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Centered

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Centered

section

variable {β : ℝ}

open MeasureTheory Finset White
open StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {X b : ℝ} {V W : Finset Site}
    {A B I Z : Finset Label} {f g i z : Sample → ℝ}

private theorem ratio (X : ℝ) (hν : ResamplesWindow β V ν) (d : Density V) :
    Estimate ν X (fun p => Real.log ((Density.ratio β d) ν p.1)) 2 := by
  refine Estimate.unit ((spin_law X ν).integrable_comp_of_integrable ((Density.log_int (β := β) d) ν)) ?_
  simp only [Real.exp_log ((Density.ratio_pos (β := β) d) _ _)]
  rw [spin_integral X ν ((Density.continuous_ratio (β := β) d) ν).measurable]
  let F : C(Pattern 2 V, ℝ) :=
    ⟨fun x => d.f x / windowDensity 2 V (β, ν) x,
      d.f.continuous.div (windowDensity 2 V _).continuous fun _ => (windowDensity_pos _ _ _).ne'⟩
  change (∫ σ, observe F σ ∂ν.toMeasure) = 1
  rw [integral_windowDensity hν]
  refine Eq.trans ?_ d.mass
  exact integral_congr_ae (ae_of_all _ fun x =>
    div_mul_cancel₀ (d.f x) (windowDensity_pos β ν x).ne')

theorem split_bound (X : ℝ) (hv : ResamplesWindow β V ν)
    (hw : ResamplesWindow β W ν) (s : Split β ν V W b) (hb : 0 ≤ b) :
    Estimate ν X (fun p => info β ν V W p.1) (b + 4) := by
  have h := ((Estimate.constant ν X hb).add (ratio X hv s.first)).add (ratio X hw s.second)
  rw [show b + 2 + 2 = b + 4 by ring] at h
  exact h.dominate ((spin_law X ν).integrable_comp_of_integrable (info_int (β := β) ν V W))
    fun p => s.compare p.1

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Centered
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {V W : Finset Site}
    {r p : ℕ} {C h N θ b : ℝ} {d : Rate} {c : Site}

variable (β) in
/-- Uniform over shapes of both records and translations of the small side. -/
def Cover (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) (p : ℕ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (c : Site) (V W : Finset Site) (h : ℝ),
    0 < h → h ≤ 1 → W ⊆ move c (box (4*r)) →
    (∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) →
    Nonempty (Split β ν V W (C * (1/h)^p))

variable (β) in
/-- The finite law is only tested on records in its resampled interior. -/
def FiniteCover (C : ℝ) (p : ℕ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (c : Site) (V W Λ : Finset Site) (σ : SpinConfiguration 2)
    (h : ℝ), 0 < h → h ≤ 1 → W ⊆ move c (box (4*r)) →
    (∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) → neighborhood (V ∪ W) ⊆ Λ →
    Nonempty (Split β (volumeLaw β Λ 0 σ) V W (C * (1/h)^p))

def Split.raise {B : ℝ} (s : Split β ν V W b) (hb : b ≤ B) : Split β ν V W B where
  first := s.first
  second := s.second
  upper σ := (s.upper σ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (s.first.pos _).le) (s.second.pos _).le)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget
end
