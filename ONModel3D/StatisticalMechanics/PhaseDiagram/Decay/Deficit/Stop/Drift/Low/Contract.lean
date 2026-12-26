module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Live
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Second
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Flow.Base
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Motion

/-! Low estimates required by the two-table observation. The static kernels are those of
the original model. The initial change of measure is charged to the moving remainder.
See positive/pinch.md (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K R : ℕ} {T : Walk μ K}
  {s w : ℝ}

/-- Data for the first two low coefficients. -/
structure LowSplit (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ)
    (site : Fin K → ↥(slab s w R)) (m : ℕ) (Λ : Scale ↥(slab s w R)) (p δ B a : ℝ) where
  tame : ∀ x, Walk.Tame μ (Q x)
  pair : ↥(slab s w R) → ↥(slab s w R) → ℝ
  triple : ↥(slab s w R) → ↥(slab s w R) → ↥(slab s w R) → ℝ
  step : ↥(slab s w R) × Fin m ≃ Fin K
  start : ↥(slab s w R) → Fin m → ℕ
  g : Record K → Fin K → ℝ
  δ₁ : Record K → Fin K → ↥(slab s w R) → ℝ
  δ₂ : Record K → Fin K → ↥(slab s w R) → ↥(slab s w R) → ℝ
  l : ℝ
  N : ℕ
  family : Low.Family S.chance.tree S.chance.noise
    (fun ξ => (S.path tame ξ).rebase pair triple) S.factor step start g δ₁ δ₂ l N
  known : ∀ j : Fin K, Report.Known j.val fun ξ => g ξ j
  gain : ∀ ξ j, g ξ j ^ 2 ≤ l/m
  nonneg : 0 ≤ l
  small : l ≤ 4
  ordered : Cut.Ordered step (Lift.height Λ)
  label : ∀ x u, site (step (x,u)) = x
  monotone : ∀ x y u, Lift.height Λ x ≤ Lift.height Λ y → start x u ≤ start y u
  phase : ∀ ξ k, 2^k ≤ Λ.T+1 → Low.phaseCharge
    (Low.initialPhase ((S.path tame ξ).rebase pair triple) step start (g ξ))
    (Cut.faceCell (Lift.height Λ) k) ≤ a * ((2:ℝ)^k)^(-(1/64:ℝ))
  static : ∀ ξ (I : Mark R), Low.startThree ((S.path tame ξ).rebase pair triple)
    (Lift.test (I.label s w)) ≤ a * I.size^(9/20:ℝ)
  rest : ∀ I : Mark R, One S.chance.tree p δ B a I (fun ξ =>
    let F := (S.path tame ξ).rebase pair triple
    √l * Low.gapRest F (g ξ) (fun j => (step.symm j).1) start (Lift.test (I.label s w)) +
      Low.errOne F m (Low.maskOne site m (δ₁ ξ)) l N (Lift.test (I.label s w)))
  moving : ∀ I : Mark R, One S.chance.tree p δ B a I (fun ξ =>
    let F := (S.path tame ξ).rebase pair triple
    √l * Low.gapThree F start (Lift.test (I.label s w)) +
      Low.errTwo F m (Low.maskTwo site m (δ₂ ξ)) l N (Lift.test (I.label s w)))

/-- The third reply has a direct Hilbert–Schmidt estimate. -/
structure LowBounds (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ)
    (site : Fin K → ↥(slab s w R)) (m : ℕ) (Λ : Scale ↥(slab s w R)) (p δ B a : ℝ) : Prop where
  split : Nonempty (LowSplit S Q site m Λ p δ B a)
  third : ∀ I : Mark R, One S.chance.tree p δ B a I (fun ξ =>
    norm 2 (Lift.sheet site m (I.label s w) (S.reported Q 3 ξ)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
