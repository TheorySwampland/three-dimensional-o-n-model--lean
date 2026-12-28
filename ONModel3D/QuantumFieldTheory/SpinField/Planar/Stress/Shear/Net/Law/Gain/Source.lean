module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Root.Tail

/-! Estimates on the original lattice grid. The phase and orientation
are fixed. Heights and the hidden spin sample are averaged after the
Gaussian noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open StatisticalMechanics.PhaseDiagram

def row (W : Grid.Window) (ν : Grid.Law) (k : ℕ) (d : ℝ) (ℓ : ℕ) (M : ℝ)
    (x : Point 2) (g : SpinGroup 3) (η : Height.Label) :=
  Grid.Net.table W ν (Grid.heights k d) k ℓ M (x,g,η)

def value {I : Type} [Fintype I] (ν : Grid.Law) (T : Grid.Table I)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (σ : SpinConfiguration 2) :=
  meanMixed ν T.signal T.velocity n i b (fun u => T.signal u σ)

def Estimate (ν : Grid.Law) (W : Grid.Window) (k : ℕ) (d : ℝ) (ℓ : ℕ)
    {L M : ℝ} (hle : L ≤ M) (E : ℝ) : Prop :=
  ∀ (x : Point 2) (g : SpinGroup 3) (n : ℕ), n = 2 ∨ n = 3 →
    let T := row W ν k d ℓ M x g
    let U := row W ν k d ℓ L x g
    let e := Grid.Net.includeIndex k hle
    (∀ i : Fin n → Grid.Net.Index k L, (∃ η, Grid.Included (U η) L n i) → ∀ b,
      (∫ η, ∫ σ, |value ν (T η) n (e ∘ i) b σ - value ν (U η) n i b σ|
        ∂ν.toMeasure ∂Height.law.toMeasure) ≤ E) ∧
    (∀ i : Fin n → Grid.Net.Index k M, Root.Trim.tail T M L i → ∀ b,
      (∫ η, ∫ σ, |value ν (T η) n i b σ|
        ∂ν.toMeasure ∂Height.law.toMeasure) ≤ E)

def Source (ν : Grid.Law) (W : Grid.Window) (k : ℕ) (d : ℝ) : Prop :=
  ∃ D q : ℝ, 0 ≤ D ∧ 0 < q ∧ ∀ L M : ℝ, 1 ≤ L → ∀ hle : L ≤ M, M ≤ 2*L →
    ∀ᶠ ℓ : ℕ in atTop, Estimate ν W k d ℓ hle (D * Real.exp (-3 * (q*M)))

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
