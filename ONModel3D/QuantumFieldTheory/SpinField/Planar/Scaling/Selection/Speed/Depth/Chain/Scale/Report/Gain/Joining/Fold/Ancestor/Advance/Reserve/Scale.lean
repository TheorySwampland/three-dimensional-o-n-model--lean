module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Compare contraction along time and localization in the box with a common rate on the short window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve

open Real

variable {k t M n a : ℕ} {C B D U c c' γ : ℝ}

theorem scale (hD : 0 < D) (h : price C γ a M t ≤ B) :
    C*(1+(M:ℝ))^a*D*exp (γ*t) ≤ B*D := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h hD.le)
  unfold price
  ring

theorem shrink (hD : 0 < D) (hc : 0 < c) (h : price C γ a M t ≤ B)
    (hB : 0 ≤ B) (he : c ≤ c') (ht : t ≤ n) :
    C*(1+(M:ℝ))^a*D*exp (γ*t-c'*n) ≤ B*D*exp (-(c*t)) := by
  rw [sub_eq_add_neg,exp_add,← mul_assoc _ (exp (γ*t))]
  exact mul_le_mul (scale hD h) (loss_le hc he ht) (exp_pos _).le (by positivity)

theorem truncate (hC : 0 < C) (hD : 0 < D) (hγ : 0 < γ) (hc : 0 < c)
    (h : price C γ a M t ≤ B) (hB : 0 ≤ B) (he : c ≤ c') (ht : t ≤ M) :
    C*(1+(M:ℝ))^a*D*exp (-(c'*M)) ≤ B*D*exp (-(c*t)) := by
  refine le_trans ?_ (shrink hD hc h hB he ht)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [show 0 ≤ γ*t by positivity]))
    (by positivity)

open Finset WordJet Reference
open Update (Layers)
open Meet.Taylor (table)

theorem leak_mono {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {H : ℕ → Layers A} {r m : ℕ}
    (h : Leakage hp H k r m M C c') (hB : 0 ≤ B) (hc : 0 < c)
    (hCB : C ≤ B) (he : c ≤ c') : Leakage hp H k r m M B c := by
  intro n T hT hn hn' U hU f hf hl
  exact (h hT hn hn' hU hf hl).mono (mul_le_mul
    (mul_le_mul_of_nonneg_right hCB hU.le)
    (loss_le hc he le_rfl) (exp_pos _).le (mul_nonneg hB hU.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
