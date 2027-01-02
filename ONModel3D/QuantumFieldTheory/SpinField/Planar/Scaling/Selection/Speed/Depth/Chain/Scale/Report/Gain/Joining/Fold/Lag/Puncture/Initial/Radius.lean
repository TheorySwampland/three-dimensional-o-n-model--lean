module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Chain.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Color
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restrict a scalar prediction to the radius of the odd arm. Weight the error by the price of promoting the exterior test back to unit radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Finset Real TreeJet WordJet PowerSeries
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] {S : Finset Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) I}
    {X : (↥S → A) → Direction} {f : I → Direction} {U : Set Site}
    {k j : ℕ} {θ η H c : ℝ}

theorem small_norm (hθ : 0 < θ) (k j : ℕ) (v : Direction) :
    testNorm k (Arm.test θ k j) v ≤ testNorm k 1 v := by
  simpa only [Arm.test,zero_div,neg_zero,zero_mul,exp_zero] using
    TreeJet.test_mono hθ.le k j v

omit [Fintype A] in
theorem small_guard (hθ : 0 < θ) (j : ℕ) (h : Guard k 1 U X H) :
    Guard k (Arm.test θ k j) U X H :=
  ⟨h.nonneg,h.region,fun y => (small_norm hθ k j _).trans (h.bound y)⟩

theorem small_prediction (hθ : 0 < θ) (j : ℕ) (h : Prediction Q k 1 U T X f H η) :
    Prediction Q k (Arm.test θ k j) U T X f H (η*exp (θ*j)) := by
  refine ⟨⟨small_guard hθ j h.link.left,small_guard hθ j h.link.right,
    mul_nonneg h.link.nonneg (exp_pos _).le,?_⟩,fun y => (small_norm hθ k j _).trans (h.bound y)⟩
  intro V F C₀ hd hv
  rw [mul_assoc]
  apply (small_norm hθ k j _).trans
  exact h.link.test hd ⟨mul_nonneg (exp_pos _).le hv.nonneg,hv.region,fun y =>
    (Expense.restore hθ k j _).trans
      (mul_le_mul_of_nonneg_left (hv.bound y) (exp_pos _).le)⟩

theorem small_mass (hθ : 0 < θ) (j : ℕ) (E : Scalar.Charge I) (k : ℕ) (f : I → Direction) :
    E.mass k (Arm.test θ k j) f ≤ E.mass k 1 f :=
  E.mean_mono fun _ => small_norm hθ k j _

theorem same_norm {v u : Direction} (h : Expense.Same k v u) (r : ℝ) :
    testNorm k r v = testNorm k r u := by
  simp only [testNorm,radius_eq]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range_succ_iff.mp hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
