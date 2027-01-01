module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Count
import Mathlib.Tactic.Positivity

/-! The bound on the restart depth may depend on the outer volume
through the number of prices. The annular rates themselves do not. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset MeasureTheory StatisticalMechanics NonGaussian Filter
open Growth.Private (Volume)
open Frontier.Letter.Physical (Screening loss loss_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Raw (Probe)
open Real (exp)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m n : ℕ} {η χ c : ℝ}

namespace Menu

variable (g : Menu ν m n η χ c)

def minimum := max 4 ⌈512*span g.R (ranks n g.R) g.m₀⌉₊
def speed := decay g.R (ranks n g.R) g.m₀
def multiplier := coefficient g.α
def width := Scene.dueAt n g.R g.m₀
def volume (i v : ℕ) := Scene.countAt m n g.R v (i+2)
def error := exp (-(g.b*g.R))
def allowance := Source.budgetAt m g.d g.R g.error

theorem lower : 4 ≤ g.minimum := le_max_left _ _

theorem ample_test {v : ℕ} (hv : g.minimum ≤ v) :
    512*span g.R (ranks n g.R) g.m₀ ≤ v :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hv))

theorem speed_pos : 0 < g.speed := g.step.decay_pos
theorem multiplier_pos : 0 < g.multiplier := g.step.coefficient_pos
theorem error_pos : 0 < g.error := Real.exp_pos _
theorem allowance_pos : 0 < g.allowance := Source.budget_pos _ _ _ g.error_pos
theorem allowance_le : g.allowance ≤ 1 := min_le_left _ _

def threshold (i v Z : ℕ) :=
  (g.grant (l := (1/2:ℝ)^Z) (r := (3/2:ℝ)^Z) (by positivity) (by positivity)
    (i+2) g.width (g.volume i v)).choose

theorem grant_at (i v Z : ℕ) :
    Grant ν g.r₀ (loss c) χ g.error (gain g.R g.s)
      ((1/2:ℝ)^Z) ((3/2:ℝ)^Z) (i+2) g.width (g.volume i v) (g.threshold i v Z) :=
  (g.grant (l := (1/2:ℝ)^Z) (r := (3/2:ℝ)^Z) (by positivity) (by positivity)
    (i+2) g.width (g.volume i v)).choose_spec

def bound (i v Z : ℕ) := g.threshold i v Z + g.d

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
