module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Fare
import Mathlib.Tactic.Linarith

/-! Bound the scalar subtraction by testing the transferred row against the constant exterior on the original report kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite


open Real (exp log)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {k : ℕ} {σ H E K : ℝ}


theorem mass (h : Route S d n) (hσ : 0 < σ)
    (hr : d.r = Arm.test σ d.k j)
    (ho : Rated S d (h.panel n) 1 d.k K 1)
    (hp : d.Paid K 1 E)
    (hn : n ≤ d.m) (hi : i < n) (a : κ) :
    testNorm d.k 1 (S.law.law (S.transfer (i+1) n (S.inside i a))) ≤
      exp (σ*j)*d.top K d.u.M E := by
  have hp₁ := hp.close ho.local_nonneg (show n-(i+1) ≤ d.m by omega) d.u.M
  have ht := (h.retained ho hn hi a).trans hp₁
  have hu := nonneg_of_mul_nonneg_left ((apply_nonneg ..).trans ht) (pow_pos d.a.pos _)
  have hv := ht.trans (mul_le_of_le_one_right hu (pow_le_one₀ d.a.pos.le d.a.small))
  change testNorm d.k d.r (S.law.law (1 * S.transfer (i+1) n (S.inside i a))) ≤ _ at hv
  rw [one_mul,hr] at hv
  exact (Expense.restore hσ d.k j _).trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)

theorem mass_le (hσ : σ ≤ 1) (h : K*(d.a.T*d.u.M)+1 ≤ exp j) (hE : E ≤ 1) :
    exp (σ*j)*d.top K d.u.M E ≤ exp (2*j) := by
  have h₁ := (add_le_add (le_refl (K*(d.a.T*d.u.M))) hE).trans h
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (σ*j)).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
