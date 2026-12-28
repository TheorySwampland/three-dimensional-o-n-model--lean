module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Family

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

/-! The compressed special conformal action on individual magnetic words. -/

namespace Compressed

def shift (u : Point 2) (w : Word) : Config 2 w.length :=
  inversion ∘ (fun j => (2:ℝ) • (w.outer j - u))

def moved (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (u : Point 2)
    (w : Word) : Space G Δ :=
  (energy Δ w.length 2 * (size Δ (shift u w) / w.scale Δ)) •
    state G Δ w.label (shift u w)

end Compressed

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
