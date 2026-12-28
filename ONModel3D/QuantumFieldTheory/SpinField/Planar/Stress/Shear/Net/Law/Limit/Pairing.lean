module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Weight

/-! The two sides of the local pairing before integrating the root
position or the marks. Neither side contains a field intensity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin

def discrete {I : Type} [Fintype I] (ν : Grid.Law) (z : Spacing → Spacing)
    (b : Spacing) (v : Site) (M : ℝ) (A : Tensor) (T : Grid.Table I)
    (u : Response.Test) : ℝ :=
  ∫ σ, Grid.centered ν (Response.Root.root ν M (Response.Root.affine A T) T)
    (shiftSpin v σ) * Response.Cell.product z b u σ ∂ν.toMeasure

def ordinary {I : Type} [Fintype I] (μ : FieldLaw 2) (M : ℝ) (A : Tensor) (T : Table I)
    (u : Response.Test) : ℝ :=
  let R := T.rootRead μ M (Response.Root.affine A T.layout)
  ∫ ω, (R ω - ∫ η, R η ∂μ.toMeasure) *
    (ω (componentTest 0 u.left) * ω (componentTest 0 u.right)) ∂μ.toMeasure

def Pairing (ν : Grid.Law) (z : Spacing → Spacing) (μ : FieldLaw 2)
    (Δ c : ℝ) (m : ℕ → ℕ) : Prop :=
  ∀ (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)),
    4 ≤ (k:ℝ) → ∀ (M : ℝ), 1 ≤ M → ∀ (a : Spacing) (t : Grid.Net.Public H)
      (u : Response.Test) (v : ℕ → Site) (x : Point 2) (A : ℕ → Tensor) (B : Tensor),
      Tendsto (fun j => position (spacing a (m j)) (v j)) atTop (𝓝 x) →
      Tendsto A atTop (𝓝 B) →
      Tendsto (fun j => discrete ν z (spacing a (m j)) (v j) M (A j)
        (Grid.Net.table W ν H k (m j) M t) u) atTop
        (𝓝 (ordinary μ M B (Sensor.table (window W c) H k hk M Δ a x t) u))

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
