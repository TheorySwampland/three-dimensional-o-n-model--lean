module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Character
import Mathlib.Tactic.Ring

/-! # Comparison of trial moments for any exterior configuration

With free interaction at the boundary, every character test supported
in the volume is dominated by its full-lattice reading. The positive
expansion of the successive powers preserves this comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open PhaseDiagram XY
open Magnetic (Tag)

variable {F Λ V : Finset Site} {ν : Channel.State}

namespace Character

def value (μ : Channel.State) (a : ℝ) (k : ℕ) (p : Charge ↥F) :=
  ∫ η, weighted a k p η ∂μ.toMeasure

theorem value_step (μ : Channel.State) (a : ℝ) (k : ℕ) (p : Charge ↥F) :
    value μ a (k+1) p = (4 * (a / F.card))^2 / 2 *
      ∑ x : ↥F, ∑ y : ↥F, (value μ a k (p*dipole x y) + value μ a k (p/dipole x y)) := by
  have hi (q : Charge ↥F) := (continuous_weighted a k q).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  have ht (x y : ↥F) : Integrable (fun η => weighted a k (p*dipole x y) η +
      weighted a k (p/dipole x y) η) μ.toMeasure :=
    (hi (p*dipole x y)).add (hi (p/dipole x y))
  unfold value
  simp_rw [step]
  rw [integral_const_mul,integral_finsetSum _
    (fun x _ => integrable_finsetSum univ fun y _ => ht x y)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => ht x y)]
  exact Finset.sum_congr rfl fun y _ => integral_add (hi _) (hi _)

theorem comparison (hν : IsFreeBoundaryState betaChi ν) (σ : Channel.Field)
    (hf : F ⊆ Λ) (a : ℝ) (k : ℕ) (p : Charge ↥F) :
    value (volumeLaw betaChi Λ 0 σ) a k p ≤ value ν a k p := by
  induction k generalizing p with
  | zero => simpa [value,weighted,power] using first hν σ hf p
  | succ k ih =>
    rw [value_step,value_step]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => add_le_add (ih _) (ih _)

theorem trivial_charge (F : Finset Site) (η : Channel.Field) :
    probe (1 : Charge ↥F) η = 1 := by
  rw [probe,chargeTest_one]
  rfl

end Character

open Character

theorem domination (hν : IsFreeBoundaryState betaChi ν) (σ : Channel.Field)
    (hv : V ⊆ Λ) (j : Tag) (hj : j.2.1 ⊆ V) (k : ℕ) :
    error (volumeLaw betaChi Λ 0 σ) j k ≤ error ν j k := by
  have h := comparison hν σ (hj.trans hv) j.2.2 (k+1) 1
  simpa only [value,weighted,trivial_charge,mul_one,power,error] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end
