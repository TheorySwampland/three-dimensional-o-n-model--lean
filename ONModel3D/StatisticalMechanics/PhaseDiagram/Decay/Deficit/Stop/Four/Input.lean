module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Mask
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Shift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Small

/-! Costs of the low responses on the live part of each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K R : ℕ} {T : Walk μ K}
  {s w : ℝ}

/-- First through third replies to the change of law, the exposed fourth cumulant,
and the third response to the full signal. -/
structure Replies (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ)
    (site : Fin K → ↥(slab s w R)) (m : ℕ) (γ : Fin K → Record K → ℝ)
    (v : Fin K → Record K → Ω → ℝ) (p δ b z σ : ℝ) : Prop where
  first : ∀ I : Mark R, One S.chance.tree p δ b σ I (fun ξ =>
    norm 2 (Low.keep (fun _ x => Lift.test (I.label s w) x)
      (Matrix.of (Low.maskOne site m (S.first Q v ξ)))))
  second : ∀ I : Mark R, One S.chance.tree p δ b σ I (fun ξ =>
    norm 2 (Low.keep (fun _ (x : ↥(slab s w R) × ↥(slab s w R)) => Lift.test (I.label s w) x.1)
      (Matrix.of fun k x => Low.maskTwo site m (S.second Q v ξ) k x.1 x.2)))
  third : ∀ I : Mark R, One S.chance.tree p δ b σ I (fun ξ =>
    norm 2 (Low.keep (fun y x => Lift.test (I.label s w) y.2 ∧
      count site y.2 (y.1.val+1) < m ∧ count site x.1 (y.1.val+1) < m ∧
      count site x.2 (y.1.val+1) < m) (S.thirdRows Q v ξ)))
  four : ∀ (I : Mark R) (t : ↥(slab s w R) → ℕ),
    (∀ k : Fin K, ∀ x, k.val < t x → count site x (k.val+1) < m) →
    One S.chance.tree p δ b z I (fun ξ =>
      norm 2 (Low.keep (fun y _ => Lift.test (I.label s w) y.2) (S.fourRows Q site γ ξ t)))
  sheet : ∀ I : Mark R, One S.chance.tree p δ b z I (fun ξ =>
    norm 2 (Lift.sheet site m (I.label s w) (S.reported Q 3 ξ)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
