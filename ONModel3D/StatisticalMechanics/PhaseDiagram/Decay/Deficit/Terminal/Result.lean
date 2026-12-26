module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Local.Cap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Local.Start
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Result

/-! The terminal bounds of slow/junction.md. Both versions use the same
mixed estimate and the same change of center on a single mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem result (h : Setting β ν i j) (hm : MirrorMoment i j ν) : Combined i j ν :=
  combined h (Fine.Past.fine_point h)
    (Deficit.Subspace.result h (Fine.Past.fine_point h) (Fine.Thin.fine_layer h) hm)

/-- On a polynomial family covering all the required tuples, the test of each
segment works for every suborder. The same family has the endpoint moment bound. -/
theorem cap_input (h : Setting β ν i j) (hm : MirrorMoment i j ν) : Cap.Input i j ν :=
  (result h hm).cap h

/-- The initial estimates with their common loss summed over all terminal orders. -/
theorem terminal_start (h : Setting β ν i j) (hm : MirrorMoment i j ν) :
    TerminalStart i j ν :=
  (result h hm).start h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
