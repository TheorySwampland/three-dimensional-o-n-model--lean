module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Square
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Truncations of a square integrable observable converge in the mirror
norm of every lattice difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter
open QFTInfra.LatticeMaximalCorrelation (Normal mem_shift)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open scoped Topology

theorem tendsto_difference (hν : Row β ν) (hX : InBox ν r X)
    (s : ℕ) (u : Site) :
    Tendsto (fun j => mirror ν (incr u (orbitCut X j)) s) atTop (𝓝 (mirror ν (incr u X) s)) := by
  let θ := fun σ : SpinConfiguration 2 => σ ∘ QFTInfra.LatticeMaximalCorrelation.axisReflection 2
      (2 * s)
  let F := fun σ => |X (moveSpin u σ)| + |X σ|
  have hm := hν.reflected
  have hp : MeasurePreserving θ ν.toMeasure ν.toMeasure := by
    simpa only [Normal.axis_mirror] using (Normal.axis 2).mirror_preserving hm (2 * s)
  have hf : MemLp F 2 ν.toMeasure :=
    (mem_shift hm u hX.memLp).abs.add hX.memLp.abs
  have hi : Integrable (fun σ => F σ * F (θ σ)) ν.toMeasure :=
    hf.integrable_mul (hf.comp_measurePreserving hp)
  have hb (j : ℕ) (σ) : |incr u (orbitCut X j) σ| ≤ F σ :=
    (abs_sub ..).trans (add_le_add (orbitCut_bound X j (moveSpin u σ)).1 (orbitCut_bound X j σ).1)
  have he (σ) : ∀ᶠ j in atTop, incr u (orbitCut X j) σ = incr u X σ := by
    filter_upwards [orbitCut_eventually X σ, orbitCut_eventually X (moveSpin u σ)] with j h₁ h₂
    exact congrArg₂ (· - ·) h₂ h₁
  unfold mirror
  apply Tendsto.sqrt
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · intro j
    have hmj := (orbitCut_bounded hX.measurable j).1
    have hme : Measurable (incr u (orbitCut X j)) :=
      (hmj.comp (hm.stationary u).measurable).sub hmj
    exact (hme.mul (hme.comp hp.measurable)).aestronglyMeasurable
  · intro j
    filter_upwards with σ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb j σ) (hb j (θ σ)) (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he σ, he (θ σ)] with j h₁ h₂
    exact congrArg₂ (· * ·) h₁.symm h₂.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement
end
