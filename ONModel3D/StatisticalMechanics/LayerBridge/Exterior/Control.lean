module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Difference
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Optimize
public import ONModel3D.StatisticalMechanics.Lateral.Entropy
public import ONModel3D.StatisticalMechanics.Translation

/-! Optimize the entropy test on the internal bonds of a window.
See os/vector/surface.md, lines 107–120, equation (8). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open MeasureTheory PhaseDiagram.XY.Current

variable {N : ℕ+} {β C : ℝ} {B : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)} {Q : Spin N → ℝ}

theorem GradientBound.energy_le (hg : GradientBound ν Q C) (hc : 0 < C)
    (hQ : Continuous Q) (hμ : ResamplesWindow β B μ) (hν : ResamplesWindow β B ν) :
    energy B (mean μ Q) ≤ 2 * C * Lateral.entropy β B μ ν := by
  refine sum_sq_le (internalBonds B) (fun e => mean μ Q e.1 - mean μ Q (target e)) hc fun w => ?_
  rw [← integral_difference hQ μ (internalBonds B) w]
  exact Lateral.integral_le_entropy hμ hν (continuous_difference hQ _ w)
    (depends_difference Q B w) (hg _ w)

theorem mean_periodic {x : Site} (hx : translate x μ = μ) (hQ : Continuous Q) (z : Site) :
    mean μ Q (x+z) = mean μ Q z := by
  have h := integral_translate x μ (atSite hQ z).continuous
  rw [hx] at h
  exact h.symm

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
