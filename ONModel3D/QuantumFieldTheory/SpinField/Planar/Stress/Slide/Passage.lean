module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Limit

/-!
# From a vanishing product to large finite deletion graphs

The radius of the ambient free box is chosen after the scale and the
tests. No uniform rate in the thermodynamic limit is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory NonGaussian Filter Construction.WallGate
open scoped Topology
open XY.Current (internalBonds)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} [Fintype ι]
    {D : ℕ → ι → Finset LatticeBond} {F : ℕ → Observable}

theorem tendsto_normalized (hν : IsFreeBoundaryState betaChi ν)
    (hd : ∀ᶠ j in atTop, Pairwise fun i l => Disjoint (D j i) (D j l))
    (h : Tendsto (fun j => ∫ σ, F j σ * (∏ i, Door.factor ν (D j i) σ) ∂ν.toMeasure)
      atTop (𝓝 0)) :
    Tendsto (fun j => (∫ σ, F j σ * Door.tilt (Finset.univ.biUnion (D j)) σ ∂ν.toMeasure) /
      Door.mass ν (Finset.univ.biUnion (D j))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using h.norm)
  filter_upwards [hd] with j hj
  simpa only [Real.norm_eq_abs] using normalized_abs_le hj hν (F j)

theorem eventually_average (hν : IsFreeBoundaryState betaChi ν)
    (hd : ∀ᶠ j in atTop, Pairwise fun i l => Disjoint (D j i) (D j l))
    (hf : ∀ᶠ j in atTop, Continuous (F j))
    (h : Tendsto (fun j => ∫ σ, F j σ * (∏ i, Door.factor ν (D j i) σ) ∂ν.toMeasure)
      atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ m in atTop, |Twist.average (Tube.weight betaChi (origin m)
      (internalBonds (box m) \ Finset.univ.biUnion (D j))) (sample (box m) (F j))| < ε := by
  have hz := (tendsto_normalized hν hd h).abs
  rw [abs_zero] at hz
  filter_upwards [hz.eventually_lt_const hε,hf] with j hj hfj
  exact (tendsto_cut hν _ hfj).abs.eventually_lt_const hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
