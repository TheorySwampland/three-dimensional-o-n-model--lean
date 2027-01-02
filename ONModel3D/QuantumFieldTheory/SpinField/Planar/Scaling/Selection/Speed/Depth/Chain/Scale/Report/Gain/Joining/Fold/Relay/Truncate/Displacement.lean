module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Remove the cutoff after shifting the same insertion to each child site of a parent cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate

open Filter Finset PowerSeries WordJet TreeJet
open Reference
open Recovery.Letter (Word)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (crop table_crop)
open Real (exp)
open scoped Classical Topology

variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {a : Letters Y} {n k j r : ℕ} {S : Finset Site} {z : Site}
    {Q : Model (↥S → Y)} {F : Word Y n → Direction} {D ε : ℝ}

theorem displacement (hε : 0 < ε) (k : ℕ) (A H M : ℝ) :
    ∃ d ≥ 2, ∀ D : ℝ, ∀ᶠ j : ℕ in atTop,
      ∀ {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
      {a : Letters Y} {n : ℕ} {S : Finset Site} {z : Site} (Q : Model (↥S → Y))
      (F : Word Y n → Direction) (O : (↥S → Y) → Direction),
      (∀ V x, 0 < entries a V x) → Homogeneous a →
      (∀ x, Q.base x = entries a S x) → ∀ hz : StatisticalMechanics.move z (box n) ⊆ S,
      Q.price (Kernel.reveal id) k 2 ≤ exp (A*j) →
      Potential.Posterior.Envelope a k (2*d) D F →
      (∀ i, testNorm k 1 (O i) ≤ exp (H*j)) →
      testNorm k 1 (Q.law (O * center Q (F ∘ crop hz)) -
        Q.law (O * center Q ((cut k (exp (ε*j)) ∘ F) ∘ crop hz))) ≤ exp (-M*j) := by
  obtain ⟨d,hd,h⟩ := price hε A H M
  refine ⟨d,hd,fun D => ?_⟩
  filter_upwards [h (((k:ℝ)+1)*D)] with j hj Y _ _ _ a n S z Q F O hp hh hm hz hq hf ho
  exact hj Q k (F ∘ crop hz) O hq (from_envelope hp hh hm hz (by omega) hf) ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
