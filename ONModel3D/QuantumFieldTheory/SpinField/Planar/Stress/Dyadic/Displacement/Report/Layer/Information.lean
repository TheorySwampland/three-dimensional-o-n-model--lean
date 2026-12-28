module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Information.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! # The information increment of one box

The logarithm of the wall likelihood splits into the difference of two
conditional log densities and an unconditional marginal term.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge LayerBridge.Exterior
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r t : ℕ}


theorem integral_log_ratio (ν : ProbabilityMeasure (SpinConfiguration 2))
    {B U : Finset Site} (hb : B ⊆ U) :
    (∫ σ, Real.log (ratio betaChi U B ν (σ, Exterior.read B σ)) ∂ν.toMeasure) =
      E ν (U \ B) - E ν U + marginalEntropy ν B := by
  have hi (V : Finset Site) :
      Integrable (fun σ => Real.log (density V σ)) ν.toMeasure :=
    (continuous_log_density V).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ =>
      Real.log (windowDensity 2 B (betaChi, ν) (Exterior.read B σ))) ν.toMeasure :=
    (((windowDensity 2 B (betaChi, ν)).continuous.comp (continuous_read B)).log
      (fun σ => (windowDensity_pos betaChi ν (Exterior.read B σ)).ne')).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) :
      Real.log (ratio betaChi U B ν (σ, Exterior.read B σ)) =
        Real.log (density U σ) - Real.log (density (U \ B) σ) -
          Real.log (windowDensity 2 B (betaChi, ν) (Exterior.read B σ)) := by
    simp only [ratio, Real.log_div (windowDensity_pos _ _ _).ne' (windowDensity_pos _ _ _).ne']
    rw [← density_ratio hb σ, Real.log_div (density_pos _ _).ne' (density_pos _ _).ne']
  simp only [he]
  rw [integral_sub ((hi U).sub' (hi (U \ B))) hj, integral_sub (hi U) (hi (U \ B))]
  unfold E marginalEntropy
  ring

theorem info_ne_top (hν : IsFreeBoundaryState betaChi ν) (h : r < t) :
    info r t ν ≠ ⊤ :=
  (Information.info_integral hν h).1

theorem info_toReal (hν : IsFreeBoundaryState betaChi ν) (h : r < t) :
    (info r t ν).toReal =
      E ν (box (t-1) \ box r) - E ν (box (t-1)) + marginalEntropy ν (box r) :=
  (Information.info_integral hν h).2.trans (integral_log_ratio ν (Cut.box_subset (by omega)))

theorem info_eq (hν : IsFreeBoundaryState betaChi ν) (h : r < t) :
    info r t ν = ENNReal.ofReal
      (E ν (box (t-1) \ box r) - E ν (box (t-1)) + marginalEntropy ν (box r)) := by
  rw [← info_toReal hν h, ENNReal.ofReal_toReal (info_ne_top hν h)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
