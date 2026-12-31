module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Condition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Density

/-! The pointwise lower density bound on the full closed interval. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open PhaseDiagram

theorem density (b : Band.Temperature) : Density b.value := by
  intro T
  obtain ⟨c,_,hc,_,h⟩ := Band.density b (XY.freeState_free b.pos.le) T
  exact ⟨c,hc,fun R hR x hx => ((h R hR).1 x hx).1⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small
