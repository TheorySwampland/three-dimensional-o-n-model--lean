module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Unitarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open QFTInfra.Foundation QFTInfra.CFT Insertion.Radial
open Filter MeasureTheory
open scoped Topology ContDiff

/-! A weak vector primary of energy strictly below two vanishes. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {q : Fin 3 → Space G Δ}

theorem WardFlux.WeakVector.zero (h : WardFlux.WeakVector G Δ d q)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (hd : d < 2) :
    ∀ a, q a = 0 :=
  zero_of_transverse h hc hb (transverse_bound hc hb) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
