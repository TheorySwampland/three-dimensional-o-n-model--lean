module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Read
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Square

/-! A late interval on which the second charge halves has a defect bounded below,
summable/loss.md (3), when the infrared amplitude of the ordinary two-point
function does not vanish. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem drop (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hp : Positive i j ν)
    (ha : Amplitude i j ν) (hn : Newtonian i j ν) (hw : Wick i j ν) (hd : Arrival i j ν) :
    Drop i j ν := by
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨θ, hθ, hd⟩ := hd
  exact drop_of_limits hp (fun a => seed (2 ^ a / 1000))
    (mul_pos hA (half_pos Radial.mass_pos)) hθ (fun a => isSource_seed _)
    (fun _ he => two_limit h hij hn hA ha he) (fun _ he => square_limit h hij hn hw hA ha he) hd

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far
