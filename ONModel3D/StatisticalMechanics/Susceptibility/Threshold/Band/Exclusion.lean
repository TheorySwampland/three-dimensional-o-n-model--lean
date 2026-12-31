module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Regularize
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window.Uniform
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Band
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Scalar.Exclusion

/-! A divergent temperature with zero magnetization cannot also
be a regular temperature of the countable family of box tests. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band

theorem no_regular (b : Temperature) {u : ℝ} (hu : 0 ≤ u)
    (hr : Response.Regular Response.Window.family u b.value) : False :=
  Shift.QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.no_regular
    b hu hr (Small.density b)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band
