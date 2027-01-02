module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Transport the centered charge at an arbitrary point. The same high moment and precision work for every bounded additional mark, even inside the charge support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement

open Finset Filter Real WordJet TreeJet Reference
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline cut)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology


theorem motion (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (A B H M : ℝ) :
    ∃ d ≥ 2, ∀ᶠ j : ℕ in atTop,
      ∀ {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
      {a : Letters Y} {n : ℕ} {S : Finset Site} {z : Site} (Q : Model (↥S → Y)),
      (∀ V x, 0 < entries a V x) → Homogeneous a →
      (∀ x, Q.base x = entries a S x) → ∀ hz : StatisticalMechanics.move z (box n) ⊆ S,
      Q.price (Kernel.reveal id) k 4 ≤ exp (A*j)^4 →
      ∀ O : (↥S → Y) → Direction, BoundedJet (baseline Q) k 4 (exp (B*j)) O →
      ∀ F : Word Y n → Direction,
        Potential.Posterior.Envelope a k (2*d) (exp (σ/2*j)) F →
      ∀ g : (↥S → Y) → Direction, (∀ i, testNorm k 1 (g i) ≤ exp (H*j)) →
      testNorm k 1 (Q.law (O * (g * Relay.center Q (F ∘ crop hz))) -
        Q.law (O * (g * Relay.center Q ((cut k (exp (σ*j)) ∘ F) ∘ crop hz)))) ≤
        exp (-M*j) := by
  obtain ⟨d,hd,ht⟩ := Relay.Truncate.moving hσ (1+2*A+B+H+M)
  refine ⟨d,hd,?_⟩
  filter_upwards [ht ((k:ℝ)+1),eventually_ge_atTop 1] with j hj hl Y _ _ _ a n S z Q
    hp hh hm hz hq O ho F hf g hg
  have h₂ : (2:ℝ) ≤ exp (j:ℝ) :=
    le_trans (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hl]) (add_one_le_exp _)
  have hu := hj _ k _ (Relay.Truncate.from_envelope hp hh hm hz (by omega) hf)
  refine (change (exp_pos _).le hq ho (exp_pos _).le hg hu).trans ?_
  refine le_trans (b := exp j * exp (A*j)^2 * exp (B*j) * exp (H*j) *
    exp (-(1+2*A+B+H+M)*j)) (by gcongr) ?_
  rw [sq,← exp_add,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
