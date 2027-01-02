module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pay a prescribed exponential accuracy for every displacement and every exterior test on the same table. -/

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

theorem price (hε : 0 < ε) (A H M : ℝ) :
    ∃ n ≥ 2, ∀ D : ℝ, ∀ᶠ j : ℕ in atTop,
      ∀ {Ω : Type} [Fintype Ω] (Q : Model Ω) (k : ℕ) (F O : Ω → Direction),
        Q.price (Kernel.reveal id) k 2 ≤ exp (A*j) →
        BoundedJet (baseline Q) k (2*n) D F →
        (∀ i, testNorm k 1 (O i) ≤ exp (H*j)) →
        testNorm k 1
          (Q.law (O * center Q F) - Q.law (O * center Q (cut k (exp (ε*j)) ∘ F))) ≤
            exp (-M*j) := by
  obtain ⟨n,hn,ht⟩ := tail hε (1+A+H+M)
  refine ⟨n,hn,fun D => ?_⟩
  filter_upwards [ht D,eventually_ge_atTop 1] with j hj hj' Ω _ Q k F O hq hf ho
  have hA : exp (A*j) ≤ exp (A*j/2)^2 := by
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    push_cast
    linarith
  have h₂ : 2 ≤ exp (j:ℝ) :=
    le_trans (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hj']) (Real.add_one_le_exp _)
  refine (Truncate.change (Real.exp_pos _).le (hq.trans hA) (hj _ k F hf) (Real.exp_pos _).le ho).trans ?_
  refine le_trans (b := exp j * exp (A*j/2)^2 * exp (H*j) * exp (-(1+A+H+M)*j))
    (by gcongr) ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
