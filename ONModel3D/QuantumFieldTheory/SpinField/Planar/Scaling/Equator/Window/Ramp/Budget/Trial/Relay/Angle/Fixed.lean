module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Peak
import Mathlib.Tactic.Linarith

/-! At a given exterior the only two remaining estimates concern the
even law and the loss in the aligned zero mode. All higher angular
frequencies have been summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D : Finset Site}
open LayerBridge.Twist (quarter)

def evenLoss (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) :=
  loss (base μ C) (signAverage β μ D C σ) (fun _ => 1)

theorem continuous_evenLoss (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) : Continuous (evenLoss β μ D C) := by
  let f (σ : SpinConfiguration 2) (y : Pattern 2 C) :=
    (Real.sqrt (signAverage β μ D C σ y) - Real.sqrt 1) ^ 2
  have hc : Continuous f.uncurry :=
    ((joint_signAverage β μ D C).sqrt.sub continuous_const).pow 2
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := base μ C) hc isCompact_univ

theorem fixed (hβ : 0 ≤ β) (hi : Invariant β μ C) (hu : ResamplesWindow β C μ)
    (h : C ⊆ D) (ht : 0 < harmonic β μ D C 1) (hs : harmonic β μ D C 1 ≤ 1 / 8)
    (hw : ∀ y i, |wire β μ D C y i| ≤ 1 / 4) (σ : SpinConfiguration 2) :
    error β μ D C (signal β μ D C) σ ≤
      24 * evenLoss β μ D C σ +
      48 * (harmonic β μ D C 2 / harmonic β μ D C 1 ^ 2) * (1 - fraction β μ D C σ) +
      480 * harmonic β μ D C 2 ^ 2 := by
  have he := (modes hβ hi h ht hs σ).fixed hu h hw (signal_bound hβ hi hu h ht σ)
  unfold evenLoss
  linarith only [he, zero_cost hβ hu h hs σ]

theorem fixed_of_quarter (hβ : 0 ≤ β) (hi : Invariant β μ C) (hu : InRegion β D μ)
    (h : C ⊆ D) (ht : 0 < harmonic β μ D C 1) (hs : harmonic β μ D C 1 ≤ 1 / 16)
    (hq : channel β μ D C (turn quarter XY.aligned) (aligned C) ≤ 1)
    (σ : SpinConfiguration 2) :
    error β μ D C (signal β μ D C) σ ≤
      24 * evenLoss β μ D C σ +
      48 * (harmonic β μ D C 2 / harmonic β μ D C 1 ^ 2) * (1 - fraction β μ D C σ) +
      480 * harmonic β μ D C 2 ^ 2 := by
  have hs' : harmonic β μ D C 1 ≤ 1 / 8 := hs.trans (by norm_num)
  exact fixed hβ hi (hu C h).window h ht hs'
    (fun y i => (wire_harmonic hβ hi (hu D le_rfl) h hs' hq y i).trans
      (by linarith only [hs])) σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
