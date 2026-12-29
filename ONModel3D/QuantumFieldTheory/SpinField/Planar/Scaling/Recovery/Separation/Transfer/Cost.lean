module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square
import Mathlib.Tactic.Ring

/-! Mean absolute conditional covariances can be computed on
a coupling and are continuous under mean square convergence of the
three conditional predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Transfer

open MeasureTheory Filter
open scoped Topology

def cost {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (p q r : Ξ → ℝ) : ℝ :=
  ∫ x, |r x - p x * q x| ∂ρ

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {P Q R : ℕ → Ξ → ℝ} {p q r : Ξ → ℝ}

theorem tendsto_cost [IsFiniteMeasure ρ] (hP : Square ρ P p)
    (hQ : Square ρ Q q) (hR : Square ρ R r) :
    Tendsto (fun n => cost ρ (P n) (Q n) (R n)) atTop (𝓝 (cost ρ p q r)) := by
  have hv := (hR.vanishes.add (hP.product hQ).neg)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hv.2
  have hi : Integrable (fun x => R n x - P n x * Q n x) ρ := ((hR.varying n).integrable one_le_two).sub
    ((hP.varying n).integrable_mul (hQ.varying n))
  have hj : Integrable (fun x => r x - p x * q x) ρ := (hR.fixed.integrable one_le_two).sub (hP.fixed.integrable_mul hQ.fixed)
  change ‖(∫ x, |R n x - P n x * Q n x| ∂ρ) - (∫ x, |r x - p x * q x| ∂ρ)‖ ≤ _
  rw [← integral_sub hi.abs hj.abs,Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (hi.abs.sub hj.abs).abs (hv.1 n).abs fun x => ?_)

  change abs (|R n x - P n x * Q n x| - |r x - p x * q x|) ≤
    |R n x - r x + -(P n x * Q n x - p x * q x)|
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  congr 1
  ring

theorem cost_eq {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω} {s : Ξ → Ω}
    (hs : MeasurePreserving s ρ μ) {X Y : Ω → ℝ}
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    cost ρ ((μ[X | m]) ∘ s) ((μ[Y | m]) ∘ s) ((μ[X * Y | m]) ∘ s) = error μ m X Y := by
  have hp : Integrable (μ[X | m] * μ[Y | m]) μ :=
    (hx.condExp one_le_two).integrable_mul (hy.condExp one_le_two)
  have hi : Integrable (fun x => |μ[X * Y | m] x - μ[X | m] x * μ[Y | m] x|) μ :=
    (integrable_condExp.sub hp).abs
  rw [← hs.map_eq] at hi ⊢
  exact (integral_map hs.measurable.aemeasurable hi.aestronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Transfer
end
