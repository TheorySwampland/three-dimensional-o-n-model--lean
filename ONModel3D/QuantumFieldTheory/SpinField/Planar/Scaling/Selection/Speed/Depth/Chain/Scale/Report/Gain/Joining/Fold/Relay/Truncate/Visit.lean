module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Return the centered clipped test to the original moving column on every translated child cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate

open Filter Finset PowerSeries WordJet TreeJet
open WordJet.Shield (average)
open UniqueCFT.Report (Law)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Real (exp)
open scoped Classical Topology

variable {Ω I : Type} [Fintype Ω] [Fintype I]
    {Q : Model Ω} {p : Law Ω} {F O : Ω → Direction}
    {A B D H M δ ε σ : ℝ} {k j r n : ℕ}

open Reference
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

theorem visit (hε : 0 < ε) (k : ℕ) (A H M : ℝ) :
    ∃ d ≥ 2, ∀ᶠ j : ℕ in atTop,
      ∀ {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
      {a : Letters Y} {n : ℕ} {S : Finset Site} {z : Site} (Q : Model (↥S → Y))
      (F : Word Y n → Direction) (O : (↥S → Y) → Direction),
      (∀ V x, 0 < entries a V x) → Homogeneous a →
      (∀ x, Q.base x = entries a S x) → ∀ hz : StatisticalMechanics.move z (box n) ⊆ S,
      Q.price (Kernel.reveal id) k 2 ≤ exp (A*j) →
      Potential.Posterior.Envelope a k (2*d) (exp (ε/2*j)) F →
      (∀ i, testNorm k 1 (O i) ≤ exp (H*j)) →
      testNorm k 1 (Q.law (O * center Q (F ∘ crop hz)) -
        Q.law (O * center Q ((cut k (exp (ε*j)) ∘ F) ∘ crop hz))) ≤ exp (-M*j) := by
  obtain ⟨d,hd,ht⟩ := moving hε (1+A+H+M)
  refine ⟨d,hd,?_⟩
  filter_upwards [ht ((k:ℝ)+1),eventually_ge_atTop 1]
    with j hj hj' Y _ _ _ a n S z Q F O hp hh hm hz hq hf ho
  have hA : exp (A*j) ≤ exp (A*j/2)^2 := by
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    push_cast
    linarith
  have h₂ : 2 ≤ exp (j:ℝ) :=
    le_trans (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hj']) (Real.add_one_le_exp _)
  have hu := hj _ k _ (from_envelope hp hh hm hz (by omega) hf)
  refine (Truncate.change (Real.exp_pos _).le (hq.trans hA) hu (Real.exp_pos _).le ho).trans ?_
  refine le_trans (b := exp j * exp (A*j/2)^2 * exp (H*j) * exp (-(1+A+H+M)*j))
    (by gcongr) ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
