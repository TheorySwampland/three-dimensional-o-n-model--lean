module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.Linarith

/-! The density of a combined white and magnetic report, with logarithmic bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (β) in
def weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) : ℝ :=
  White.weight β ν X U D p.1 * factor A p

variable (β) in
/-- Joint density on the true spins J, white entries D, and magnetic
entries A, after integrating out the other spins in U. -/
def density (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) : ℝ :=
  ∫ η, weight β ν X U D A (fill (U \ J) (p, η)) ∂reference 2 (U \ J)

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}

theorem density_empty (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (p : Sample) :
    density β ν X U J D ∅ p = White.density β ν X U J D p.1 := by
  simp only [density,weight,fill,factor,prod_empty,mul_one,White.density]

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}

theorem measurable_weight (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) : Measurable (weight β ν X U D A) :=
  ((White.measurable_weight ν X U D).comp measurable_fst).mul (measurable_factor A)

theorem weight_pos (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) : 0 < weight β ν X U D A p :=
  mul_pos (White.weight_pos ..) (factor_pos ..)

theorem weight_on (ν : Channel.State) (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) : On U D A (weight β ν X U D A) :=
  fun p q h₁ h₂ h₃ => congrArg₂ (· * ·) (White.weight_on ν X hd p.1 q.1 h₁ h₂)
    (factor_on ha h₁ h₃)

theorem measurable_density (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) : Measurable (density β ν X U J D A) :=
  (((measurable_weight ν X U D A).comp (measurable_fill (U \ J))).stronglyMeasurable.integral_prod_right'
    (ν := reference 2 (U \ J))).measurable

theorem density_on (ν : Channel.State) (X : ℝ) (J : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    On J D A (density β ν X U J D A) := by
  intro p q h₁ h₂ h₃
  refine integral_congr_ae (ae_of_all _ fun η => weight_on ν X hd ha _ _ ?_ h₂ h₃)
  intro i hi
  by_cases h : i ∈ J
  · simp [fill,White.fill,fillRegion,h,h₁ i h]
  · simp [fill,White.fill,fillRegion,hi,h]

theorem fiber_integrable (ν : Channel.State) (X : ℝ) (U V : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :
    Integrable (fun η => weight β ν X U D A (fill V (p,η))) (reference 2 V) := by
  have h := ((White.fiber_integrable (β := β)) ν X U V D p.1).mul_const ((3 / 2 : ℝ)^A.card)
  have hm := (((measurable_weight (β := β)) ν X U D A).comp (measurable_fill V)).comp
    (measurable_prodMk_left (x := p))
  refine h.mono' hm.aestronglyMeasurable (ae_of_all _ fun η => ?_)
  rw [Real.norm_of_nonneg (weight_pos ..).le]
  exact mul_le_mul_of_nonneg_left (factor_bounds A _).2 (White.weight_pos ..).le

theorem density_bounds (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :
    White.density β ν X U J D p.1 * (1 / 2 : ℝ)^A.card ≤ density β ν X U J D A p ∧
    density β ν X U J D A p ≤ White.density β ν X U J D p.1 * (3 / 2 : ℝ)^A.card := by
  have h := (White.fiber_integrable (β := β)) ν X U (U \ J) D p.1
  have hi := (fiber_integrable (β := β)) ν X U (U \ J) D A p
  rw [White.density,← integral_mul_const,← integral_mul_const]
  exact ⟨integral_mono (h.mul_const _) hi fun η =>
    mul_le_mul_of_nonneg_left (factor_bounds A _).1 (White.weight_pos ..).le,
    integral_mono hi (h.mul_const _) fun η =>
    mul_le_mul_of_nonneg_left (factor_bounds A _).2 (White.weight_pos ..).le⟩

theorem density_pos (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :
    0 < density β ν X U J D A p :=
  (mul_pos (White.density_pos ..) (pow_pos (by norm_num) _)).trans_le (density_bounds ..).1

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

theorem log_integrable (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A B : Finset Tag) :
    Integrable (fun p => Real.log (density β ν X U J D A p)) (Magnetic.law ν X B) := by
  let l := (1 / 2 : ℝ) ^ A.card
  let r := (3 / 2 : ℝ) ^ A.card
  have hl : 0 < l := by unfold l; positivity
  have hr : 0 < r := by unfold r; positivity
  have hi := (marginal ν X B).integrable_comp_of_integrable
    ((White.log_integrable (β := β)) ν X U J D)
  refine (hi.abs.add (integrable_const (|Real.log l| + |Real.log r|))).mono'
    (measurable_density ν X U J D A).log.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  let t := White.density β ν X U J D p.1
  let h := density β ν X U J D A p
  have ht : 0 < t := White.density_pos ..
  have hh : 0 < h := density_pos ..
  have h₁ : Real.log (t * l) ≤ Real.log h :=
    Real.log_le_log (mul_pos ht hl) (density_bounds ..).1
  have h₂ : Real.log h ≤ Real.log (t * r) :=
    Real.log_le_log hh (density_bounds ..).2
  rw [Real.log_mul ht.ne' hl.ne'] at h₁
  rw [Real.log_mul ht.ne' hr.ne'] at h₂
  change ‖Real.log h‖ ≤ |Real.log t| + (|Real.log l| + |Real.log r|)
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith only [h₁, neg_abs_le (Real.log t), neg_abs_le (Real.log l), abs_nonneg (Real.log r)]
  · linarith only [h₂, le_abs_self (Real.log t), le_abs_self (Real.log r), abs_nonneg (Real.log l)]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
