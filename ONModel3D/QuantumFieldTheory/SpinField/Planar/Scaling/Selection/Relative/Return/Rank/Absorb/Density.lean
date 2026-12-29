module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Erase.Basic

/-! The corner ratio evaluated on a configuration is a quotient
of four densities of actual spin windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read)
open NonGaussian (betaChi)
open Empirical (join join_read pairDensity tripleDensity cornerRatio)

theorem cornerRatio_read (π : ProbabilityMeasure (SpinConfiguration 2))
    {J U W : Finset Site} (hJU : Disjoint J U) (hJW : Disjoint J W)
    (hWU : Disjoint (J ∪ W) U) (σ : SpinConfiguration 2) :
    cornerRatio π betaChi hJU hJW hWU (read J σ,read U σ,read W σ) =
      density π (J ∪ W ∪ U) σ * density π J σ /
        (density π (J ∪ U) σ * density π (J ∪ W) σ) := by
  change windowDensity 2 _ _ (join hWU (join hJW (read J σ,read W σ),read U σ)) *
      windowDensity 2 J _ (read J σ) /
      (windowDensity 2 _ _ (join hJU (read J σ,read U σ)) *
        windowDensity 2 _ _ (join hJW (read J σ,read W σ))) = _
  simp only [join_read,density]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
