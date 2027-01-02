module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pay the loss of translating the clipped cell on the common domain. Its amplitude uses a single exponential at the tested order and is removed on both copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Translate

open Filter Finset PowerSeries WordJet Reference TreeJet
open Exchange.Lift (view Move)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S : Finset Site} {a : Site} {r η M H B : ℝ}
    {F G O P : (↥S → A) → Direction}
open Relay Relay.Truncate
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

omit [Fintype A] [Nonempty A] in
theorem input {T : Finset Site}
    (h₀ : StatisticalMechanics.move 0 T ⊆ S)
    (ha : StatisticalMechanics.move a T ⊆ S)
    (f : (↥T → A) → Direction) :
    Tracks a (f ∘ crop h₀) (f ∘ crop ha) := by
  intro y
  exact congrArg f (funext fun i => congrArg y (by
    change a + (0 + i.val) = a + i.val
    rw [zero_add]))

theorem absorb (k : ℕ) (A H M : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ h ≤ k,
      3*((h:ℝ)+1)^2 * exp j * exp (H*j) * exp (-(3+A+H+M)*j) * exp (A*j) ≤
        exp (-(M+1)*j) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (3*((k:ℝ)+1)^2)] with j hj h hh
  refine le_trans (b := exp j * exp j * exp (H*j) * exp (-(3+A+H+M)*j) * exp (A*j)) ?_ ?_
  · have h' : 3*((h:ℝ)+1)^2 ≤ exp j := le_trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add (Nat.cast_le.mpr hh) le_rfl) 2) (by norm_num)) hj
    gcongr
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem absorb_three (M : ℝ) :
    ∀ᶠ j : ℕ in atTop, exp (-(M+1)*j) + (exp (-(M+1)*j) + exp (-(M+1)*j)) ≤ exp (-M*j) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop
    (R := ℝ))).eventually_ge_atTop 3] with j hj
  refine le_trans (b := exp j * exp (-(M+1)*j)) ?_ ?_
  · exact le_trans (le_of_eq (by ring : exp (-(M+1)*j) + (exp (-(M+1)*j) + exp (-(M+1)*j)) =
      3 * exp (-(M+1)*j))) (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Translate
end
