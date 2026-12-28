module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Pairing

/-! Local pairings with converging weights for pairs and triples. -/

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

def discreteWeight {I : Type} [Fintype I] (ν : Grid.Law) (z : Spacing → Spacing)
    (b : Spacing) (v : Site) (M : ℝ) (w : Weight I) (T : Grid.Table I)
    (u : Response.Test) : ℝ :=
  ∫ σ, Grid.centered ν (Response.Root.root ν M w T)
    (shiftSpin v σ) * Response.Cell.product z b u σ ∂ν.toMeasure

def ordinaryWeight {I : Type} [Fintype I] (μ : FieldLaw 2) (M : ℝ) (w : Weight I) (T : Table I)
    (u : Response.Test) : ℝ :=
  let R := T.rootRead μ M w
  ∫ ω, (R ω - ∫ η, R η ∂μ.toMeasure) *
    (ω (componentTest 0 u.left) * ω (componentTest 0 u.right)) ∂μ.toMeasure

def WeightedPairing (ν : Grid.Law) (z : Spacing → Spacing) (μ : FieldLaw 2)
    (Δ c : ℝ) (m : ℕ → ℕ) : Prop :=
  ∀ (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)),
    4 ≤ (k:ℝ) → ∀ (M : ℝ), 1 ≤ M → ∀ (a : Spacing) (t : Grid.Net.Public H)
      (u : Response.Test) (v : ℕ → Site) (x : Point 2)
      (A : ℕ → Weight (Grid.Net.Index k M)) (B : Weight (Grid.Net.Index k M)),
      Tendsto (fun j => position (spacing a (m j)) (v j)) atTop (𝓝 x) →
      (∀ n : ℕ, 2 ≤ n → n ≤ 3 → ∀ i b, Tendsto (fun j => A j n i b) atTop (𝓝 (B n i b))) →
      Tendsto (fun j => discreteWeight ν z (spacing a (m j)) (v j) M (A j)
        (Grid.Net.table W ν H k (m j) M t) u) atTop
        (𝓝 (ordinaryWeight μ M B (Sensor.table (window W c) H k hk M Δ a x t) u))

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
