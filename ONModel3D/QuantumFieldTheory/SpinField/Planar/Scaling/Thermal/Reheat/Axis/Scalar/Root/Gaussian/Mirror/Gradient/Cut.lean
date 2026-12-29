module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Gradient.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Cut

/-! Taking the same truncation in both reflected factors preserves
the transverse estimate in the local square-integrable limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Displacement
open QFTInfra.LatticeMaximalCorrelation (Normal incr mem_shift)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open Shell (mirror)
open scoped Topology

variable (b : Length.Band) {X : Observable} {r : ℕ}

private theorem tendsto_mirror (s : ℕ) {F : ℕ → Observable} {D : Observable}
    (hF : ∀ j, Measurable (F j)) (hD : MemLp D 2 (XY.freeState b).toMeasure)
    (hb : ∀ j σ, |F j σ| ≤ D σ) (he : ∀ σ, ∀ᶠ j in atTop, F j σ = X σ) :
    Tendsto (fun j => mirror (XY.freeState b) (F j) s) atTop (𝓝 (mirror (XY.freeState b) X s)) := by
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axis.mirror (2*s)
  have hp : MeasurePreserving θ (XY.freeState b).toMeasure (XY.freeState b).toMeasure :=
    axis.mirror_preserving (Length.input b).reflected (2*s)
  have hi : Integrable (fun σ => D σ * D (θ σ)) (XY.freeState b).toMeasure :=
    hD.integrable_mul (hD.comp_measurePreserving hp)
  simp only [mirror,← axis_mirror_eq]
  apply Tendsto.sqrt
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · intro j
    exact ((hF j).mul ((hF j).comp hp.measurable)).aestronglyMeasurable
  · intro j
    filter_upwards with σ
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hb j σ) (hb j (θ σ)) (abs_nonneg _) ((abs_nonneg _).trans (hb j σ))
  · filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he σ,he (θ σ)] with j h₁ h₂
    exact congrArg₂ (· * ·) h₁.symm h₂.symm

theorem tendsto_mirror_cut (hX : InBox (XY.freeState b) r X) (s : ℕ) :
    Tendsto (fun j => mirror (XY.freeState b) (orbitCut X j) s)
      atTop (𝓝 (mirror (XY.freeState b) X s)) :=
  tendsto_mirror b s (fun j => (orbitCut_bounded hX.measurable j).1) hX.memLp.abs
    (fun j σ => (orbitCut_bound X j σ).1) (orbitCut_eventually X)

theorem tendsto_difference (hX : InBox (XY.freeState b) r X) (s : ℕ) (u : Site) :
    Tendsto (fun j => mirror (XY.freeState b) (incr u (orbitCut X j)) s)
      atTop (𝓝 (mirror (XY.freeState b) (incr u X) s)) := by
  let D (σ : SpinConfiguration 2) := |X (moveSpin u σ)| + |X σ|
  have hm := (Length.input b).reflected
  have hD : MemLp D 2 (XY.freeState b).toMeasure :=
    (mem_shift hm u hX.memLp).abs.add hX.memLp.abs
  refine tendsto_mirror b s ?_ hD ?_ ?_
  · intro j
    have hj := (orbitCut_bounded hX.measurable j).1
    exact (hj.comp (hm.stationary u).measurable).sub hj
  · intro j σ
    exact (abs_sub ..).trans
      (add_le_add (orbitCut_bound X j (moveSpin u σ)).1 (orbitCut_bound X j σ).1)
  · intro σ
    filter_upwards [orbitCut_eventually X σ,orbitCut_eventually X (moveSpin u σ)] with j h₁ h₂
    exact congrArg₂ (· - ·) h₂ h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
