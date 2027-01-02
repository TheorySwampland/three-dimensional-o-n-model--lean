module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose a single even moment order before requesting its bound on any of the actual inserted columns. -/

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

theorem tail (hε : 0 < ε) (M : ℝ) :
    ∃ n ≥ 2, ∀ D : ℝ, ∀ᶠ j : ℕ in atTop,
      ∀ {Ω : Type} [Fintype Ω] (p : Law Ω) (k : ℕ) (F : Ω → Direction),
        BoundedJet p k (2*n) D F →
          BoundedJet p k 2 (exp (-M*j)) (F - cut k (exp (ε*j)) ∘ F) := by
  obtain ⟨u,hu⟩ := exists_nat_gt ((2*M+1)/ε)
  have hl := (div_lt_iff₀ hε).mp hu
  let r := 2*(u+1)
  have hr : 2*M+1 ≤ (r:ℝ)*ε := by
    unfold r
    push_cast
    linarith only [hl,hε,mul_nonneg (Nat.cast_nonneg (α := ℝ) u) hε.le]
  refine ⟨u+2,by omega,fun D => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (D^(r+2))]
    with j hj Ω _ p k F h
  have h₀ : D^(r+2) ≤ exp j :=
    hj.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [show 2*(u+2) = r+2 by unfold r; omega] at h
  refine cut_error (Real.exp_pos _) (Real.exp_pos _).le h ?_
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans ?_
  rw [← Real.exp_neg,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_natCast_mul,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
