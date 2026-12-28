module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Fresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Table

/-!
# Information of the actual finite noisy observation

The entropy table is used only through a one-sided comparison on
the empty bottom record.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open scoped ENNReal

def PanelFee (ν : Channel.State) (X : ℝ) (T : Table ν) : Prop :=
  ∀ (P : Finset Site) (Y : Panel),
    let obs : Sample → (↥Y.support × Fin 2 → ℝ) :=
      fun x i => x.2 (i.1.val, Y.weight i.1.val) i.2
    let μ := law ν X
    let h := InformationTheory.klDiv
      (μ.map (fun x => (obs x, LayerBridge.Exterior.read P x.1)))
      ((μ.map obs).prod (ν.toMeasure.map (LayerBridge.Exterior.read P)))
    h ≠ ⊤ → cmi T.H (truth P) (truth ∅) Y.read ≤ h.toReal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White
end
