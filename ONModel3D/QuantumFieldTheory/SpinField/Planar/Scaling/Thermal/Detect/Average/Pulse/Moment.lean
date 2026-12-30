module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Layer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Even moments of a magnetic reading in a finite region and in its thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Pulse

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics

open Budget.Trial

open Critical PhaseDiagram
open Stress.Fixed.Construction.SmallWindow (even_moment_le)

variable {ν : Channel.State} {L : ℝ}

theorem reading_form (hν : Row β ν) (F : Finset Site) (a : ℝ) :
    spinForm ν F (fun _ => |a/F.card|) =
      ∫ σ, ‖Relay.reading F a σ‖^2 ∂ν.toMeasure := by
  rw [Relay.reading_square,spinForm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sq,sq_abs,Thermal.Dose.pair,
    integral_spin_inner_eq hν.stationary]

theorem even (hν : Row β ν) (F : Finset Site) (a : ℝ)
    (hL : 0 ≤ L) (hb : (∫ σ, ‖Relay.reading F a σ‖^2 ∂ν.toMeasure) ≤ L) (k : ℕ) :
    (∫ σ, (4 * ‖Relay.reading F a σ‖)^(2*k) ∂ν.toMeasure) ≤
      (32:ℝ)^k * (4 * (4 * Real.exp 1 * k)^k * L^k) := by
  have hh := (reading_form hν F a).trans_le hb
  have hu (i : Fin 2) : (∫ σ, |Relay.reading F a σ i|^(2*k) ∂ν.toMeasure) ≤
      2 * (4 * Real.exp 1 * k)^k * L^k := by
    simpa only [Relay.reading_apply,Finset.mul_sum] using
      SmallWindow.even_moment_le (c := fun _ => a / F.card) hν hL hh i k
  have hc : Continuous fun σ => (4 * ‖Relay.reading F a σ‖)^(2*k) :=
    (continuous_const.mul (Relay.continuous_reading F a).norm).pow _
  have ht (i : Fin 2) : Continuous fun σ => |Relay.reading F a σ i|^(2*k) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (Relay.continuous_reading F a)).abs.pow _
  have hi (i : Fin 2) := (ht i).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hs := integrable_finsetSum univ fun i _ => hi i
  refine (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hs.const_mul ((32:ℝ)^k)) (fun σ => planar_power _ k)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i),Fin.sum_univ_two]
  exact mul_le_mul_of_nonneg_left ((add_le_add (hu 0) (hu 1)).trans_eq (by ring)) (by positivity)

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics

open Budget.Trial

open PhaseDiagram XY
open scoped InnerProductSpace

namespace Character
open Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Character

variable {F Λ : Finset Site} {ν : Channel.State}

theorem first (hν : Row β ν) (σ : Channel.Field) (hf : F ⊆ Λ)
    (p : XY.Charge ↥F) :
    (∫ η, probe p η ∂(volumeLaw β Λ 0 σ).toMeasure) ≤
      ∫ η, probe p η ∂ν.toMeasure := by
  have hb := hν.pos.le
  rw [hν.state]
  refine le_trans (b := readings (XY.freeLaw β Λ) (probe p)) ?_
    (XY.readings_le_free_cluster hb le_rfl hf eventually_subset_box (XY.freeState_cluster _) p 1)
  rw [readings,XY.freeLaw,integral_volumeLaw,integral_volumeLaw]
  refine le_of_eq (congrArg (finiteExpectation (N := 2) β Λ 0) ?_)
  funext η
  change XY.chargeTest p 1 (fun i => fillRegion Λ σ η i.val) =
    XY.chargeTest p 1 (fun i => fillRegion Λ XY.aligned η i.val)
  simp only [fillRegion,dite_eq_left (hf (Subtype.property _))]

end Character

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics

open Budget.Trial

open PhaseDiagram XY
open Magnetic (Tag)

variable {F Λ V : Finset Site} {ν : Channel.State}

namespace Character
open Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Character

theorem comparison (hν : Row β ν) (σ : Channel.Field)
    (hf : F ⊆ Λ) (a : ℝ) (k : ℕ) (p : XY.Charge ↥F) :
    value (volumeLaw β Λ 0 σ) a k p ≤ value ν a k p := by
  induction k generalizing p with
  | zero => simpa [value,weighted,power] using first hν σ hf p
  | succ k ih =>
    rw [value_step,value_step]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => add_le_add (ih _) (ih _)

end Character

open Character

theorem domination (hν : Row β ν) (σ : Channel.Field)
    (hv : V ⊆ Λ) (j : Magnetic.Tag) (hj : j.2.1 ⊆ V) (k : ℕ) :
    error (volumeLaw β Λ 0 σ) j k ≤ error ν j k := by
  have h := Character.comparison hν σ (hj.trans hv) j.2.2 (k+1) 1
  simpa only [value,weighted,trivial_charge,mul_one,power,error] using h

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Pulse
end
