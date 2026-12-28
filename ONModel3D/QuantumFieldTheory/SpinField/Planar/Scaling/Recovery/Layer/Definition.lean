module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Noise

/-!
# Information retained by a report inside the reflected experiment

The noisy panel is sampled in the original cube. The opposite cube
is read exactly. The panel and its precision cap may be chosen before
any bounded observable on the opposite cube is specified.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer

open Critical NonGaussian Scaling Scaling.Equator.Window MeasureTheory Filter
open StatisticalMechanics InformationTheory Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord noisy)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Foundation

abbrev pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (A B : Finset Site) :=
  ν.toMeasure.map fun σ => (LayerBridge.Exterior.read A σ, LayerBridge.Exterior.read B σ)

def panelCost (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : ℝ)
    (Y : Ramp.Panel) (B : Finset Site) :=
  klDiv ((ν.toMeasure.prod (Report.Gaussian.law (Coord Y))).map fun p =>
    (noisy X Y p, LayerBridge.Exterior.read B p.1))
    (((ν.toMeasure.prod (Report.Gaussian.law (Coord Y))).map (noisy X Y)).prod
      (ν.toMeasure.map (LayerBridge.Exterior.read B)))

def Shield (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ a : Spacing in atBot,
    ∃ (A B : Finset Site) (Y : Ramp.Panel),
      location a ⁻¹' cube ⊆ (A : Set Site) ∧
      axisReflection 0 0 '' (location a ⁻¹' cube) ⊆ (B : Set Site) ∧
      Disjoint A B ∧ (Y.support : Set Site) ⊆ location a ⁻¹' cube ∧ Y.Fits A M ∧
      Report.Layer.cmi ν ∅ B A ≤
        (panelCost ν (boxSum ν (2 * (3 * (4 * ⌈a.val⁻¹⌉₊)))) Y B).toReal + ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer
end
