module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Insertion

/-! Radial tests of the two centers and the four paths of a single edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

def Equal (x y : Window.Sample m) : Prop :=
  (∀ p, ‖x.1 p‖ = ‖y.1 p‖) ∧ ∀ i j, ‖x.2 i j‖ = ‖y.2 i j‖

def Test (f : Window.Sample m → ℝ) := ∀ x y, Equal x y → f x = f y

variable [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}

structure Control (G : Graph N V E) (t : E → ℝ) (m : ℕ) (Δ : ℝ) (e : E) : Prop where
  ht : ∀ j, |t j| ≤ 1
  size : 0 < Δ
  short : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)
  bound : Integrable (Window.bound G.β) (Window.law G.β m Δ)
  inserts : Trace.Inserts (G.u e) (G.v e)
    (fun σ => Tilted.bias G t σ * (Real.exp (G.H σ) : ℂ)) (partition G.H * Tilted.mass G t)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial
end
