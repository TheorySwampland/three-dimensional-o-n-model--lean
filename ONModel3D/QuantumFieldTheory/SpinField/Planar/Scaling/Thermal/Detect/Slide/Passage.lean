module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Limit

/-! From a vanishing product along a sequence of rows to large finite
deletion graphs. The ambient box is chosen after the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory NonGaussian Filter Construction.WallGate
open scoped Topology
open XY.Current (internalBonds)

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

variable {ι : Type} [Fintype ι]
    {D : ℕ → ι → Finset LatticeBond} {F : ℕ → Observable}

theorem tendsto_normalized (hν : ∀ j, Row (θ j) (μ j))
    (hd : ∀ᶠ j in atTop, Pairwise fun i l => Disjoint (D j i) (D j l))
    (h : Tendsto (fun j => ∫ σ, F j σ * (∏ i, Door.factor (θ j) (μ j) (D j i) σ) ∂(μ j).toMeasure)
      atTop (𝓝 0)) :
    Tendsto (fun j => (∫ σ,
        F j σ * Door.tilt (θ j) (Finset.univ.biUnion (D j)) σ ∂(μ j).toMeasure) /
      Door.mass (θ j) (μ j) (Finset.univ.biUnion (D j))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using h.norm)
  filter_upwards [hd] with j hj
  simpa only [Real.norm_eq_abs] using normalized_abs_le hj (hν j) (F j)

theorem eventually_average (hν : ∀ j, Row (θ j) (μ j))
    (hd : ∀ᶠ j in atTop, Pairwise fun i l => Disjoint (D j i) (D j l))
    (hf : ∀ᶠ j in atTop, Continuous (F j))
    (h : Tendsto (fun j => ∫ σ, F j σ * (∏ i, Door.factor (θ j) (μ j) (D j i) σ) ∂(μ j).toMeasure)
      atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ m in atTop, |Twist.average (Tube.weight (θ j) (origin m)
      (internalBonds (box m) \ Finset.univ.biUnion (D j))) (sample (box m) (F j))| < ε := by
  have hz := (tendsto_normalized hν hd h).abs
  rw [abs_zero] at hz
  filter_upwards [hz.eventually_lt_const hε,hf] with j hj hfj
  exact (tendsto_cut (hν j) _ hfj).abs.eventually_lt_const hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide
end
