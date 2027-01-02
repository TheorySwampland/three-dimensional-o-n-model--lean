module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay for the entire telescoping time and the terminal error by one prescribed exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope

open Filter Asymptotics
open Meet (PositiveScale window)
open Actual.Ancestor.Horizon (Wide)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Real (exp)
open scoped Topology

variable {l g : Filter ℕ} {w J a : ℕ → ℝ} {R S j : ℕ → ℕ}
    {b m d P : ℕ}

theorem pay (ha : PositiveScale l (scale j)) {E : ℕ → ℝ}
    (hE : Rapid l (scale j) E) (d M : ℕ) :
    ∀ᶠ s in l, ((d*j s:ℕ):ℝ)*E s + exp (-(↑(M+1:ℕ):ℝ)*j s) ≤ exp (-(M:ℝ)*j s) := by
  have hw : Bounded l (scale j) (fun s => (j s:ℝ)) := by
    refine ⟨1,zero_le_one,Eventually.of_forall fun s => ⟨Nat.cast_nonneg _,?_⟩⟩
    rw [exact_window,one_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have he := ((constant ha (Nat.cast_nonneg d)).mul hw).times hE
  filter_upwards [ha.large,he (↑(M+1:ℕ)) (Nat.cast_nonneg _)] with s hs hu
  have ht := hu.2
  rw [exact_window,← neg_mul,← Nat.cast_mul] at ht
  refine (add_le_add ht le_rfl).trans ?_
  rw [← mul_two]
  have h₂ : 2 ≤ exp (j s) := by
    simp only [exact_window] at hs
    linarith only [hs,Real.add_one_le_exp (j s)]
  refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  push_cast
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end
