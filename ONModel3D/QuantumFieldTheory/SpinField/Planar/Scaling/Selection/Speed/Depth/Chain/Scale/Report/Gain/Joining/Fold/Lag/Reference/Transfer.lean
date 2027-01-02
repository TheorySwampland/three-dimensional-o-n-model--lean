module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Compare an ordinary pair and its centered insertion in one translation. The spatial bound and cutoff order are fixed before the table and both points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Filter Finset PowerSeries WordJet TreeJet Reference
open Exchange.Lift (Move)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] {S : Finset Site} {j k : ℕ}
    {a : Site} {D H M : ℝ}

def Transfer (Q : Model (↥S → A)) (V : Word A (j^2) → Direction)
    (k : ℕ) (B H ε : ℝ) : Prop :=
  ∀ a : Site, ‖a‖ ≤ B → ∀ F G : (↥S → A) → Direction, Translate.Tracks a F G →
    (∀ y, testNorm k 1 (F y) ≤ H) → (∀ y, testNorm k 1 (G y) ≤ H) →
    ∀ h₀ : StatisticalMechanics.move 0 (box (j^2)) ⊆ S,
    ∀ ha : StatisticalMechanics.move a (box (j^2)) ⊆ S,
      testNorm k 1 (Q.law F - Q.law G) ≤ ε ∧
      testNorm k 1 (Q.law (F * Relay.center Q (V ∘ crop h₀)) -
        Q.law (G * Relay.center Q (V ∘ crop ha))) ≤ ε

theorem ordinary (k : ℕ) (D H M : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ((k:ℝ)+1)^2 * exp (H*j) * exp (-(3+D+H+M)*j) ≤ exp (-M*j) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (((k:ℝ)+1)^2)] with j hj
  change ((k:ℝ)+1)^2 ≤ exp (j:ℝ) at hj
  refine le_trans (b := exp j * exp (H*j) * exp (-(3+D+H+M)*j)) (by gcongr) ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) j,mul_nonneg hD (Nat.cast_nonneg j)]

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}

theorem transfer (k : ℕ) (D H M : ℝ) (hD : 0 ≤ D) :
    ∃ d ≥ 2, ∀ᶠ j : ℕ in atTop,
      ∀ {s : ℕ} {x : X} {S : Finset Site} {B : ℝ}
        (hp : Baseline U s (-(j:ℤ))) (_hc : Consistent U s (-(j:ℤ))),
      Move U s (-(j:ℤ)) x S k B (exp (-(3+D+H+M)*j)) →
      ∀ {q : Letters A} (V : Word A (j^2) → Direction),
      (∀ W y, 0 < entries q W y) → Homogeneous q →
      (∀ y, (table hp S x).base y = entries q S y) →
      (table hp S x).price (Kernel.reveal id) k 2 ≤ exp (D*j) →
      Potential.Posterior.Envelope q k (2*d) (exp (1/2*j)) V →
      Transfer (table hp S x) V k B (exp (H*j)) (exp (-M*j)) := by
  obtain ⟨d,hd,h⟩ := Translate.translated (U := U) k D H M hD
  refine ⟨d,hd,?_⟩
  filter_upwards [h,ordinary k D H M hD] with j ht he s x S B hp hc hmove q V hq hh hb hQ
    hV a ha F G hg hF hG h₀ h₁
  refine ⟨(hg.law hp hc hmove ha (Real.exp_pos _) hF (Real.exp_pos _).le).trans he,?_⟩
  exact ht F G hp hc hmove ha hg hF hG V h₀ h₁ hq hh hb hQ hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
