module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Weight

/-! Distributional comparison of the two finite insertions through
the common slice. The power p−9 is positive, so the errors vanish
without differentiating an approximating family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ}
    {x y : Point 2} {r : Spacing}

open Insertion.Radial (Space BoundedOrbit Band Lowest)

namespace Table

variable {A : Table ι} {B : Table κ} {C : Table τ}
    {v : Space (magneticExtension K) Δ}

variable {u : Space (magneticExtension K) Δ} {α : Point 2 → ℝ}

theorem left_limit (hl : MagneticLaw μ K Δ) (hp : 9 < p)
    (ha : A.Represents (magneticExtension K) Δ p u) (hb : B.valid)
    (hd : C.Represents (magneticExtension K) Δ p v)
    (hα : Continuous α) (hs : tsupport α ⊆ ringRegion) :
    Tendsto (fun r => ∫ x, α x * (slice (magneticExtension K) Δ r A B v x -
      finite (magneticExtension K) Δ r u B C x 0)) atBot (𝓝 0) :=
  ring_limit (M := farCost μ (magneticExtension K) Δ A B C v +
    finiteCost μ (magneticExtension K) Δ p A u B C) hp hα hs
    (fun hr _ hx => left_error hl (by linarith) ha hb hd hr hx)

theorem right_limit (hl : MagneticLaw μ K Δ) (hp : 9 < p)
    (ha : A.valid) (hb : B.Represents (magneticExtension K) Δ p u)
    (hd : C.Represents (magneticExtension K) Δ p v) (hv : Lowest v)
    (hα : Continuous α) (hs : tsupport α ⊆ ringRegion) :
    Tendsto (fun r => ∫ x, α x * (slice (magneticExtension K) Δ r A B v x -
      finite (magneticExtension K) Δ r u A C (-x) 0)) atBot (𝓝 0) :=
  ring_limit (M := farCost μ (magneticExtension K) Δ A B C v +
    finiteCost μ (magneticExtension K) Δ p B u A C) hp hα hs
    (fun hr _ hx => right_error hl (by linarith) ha hb hd hv hr hx)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
