module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Handoff.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pay the short-template sum before setting the new arm cutoff. Its size is determined solely by the old diagram and the retained exterior shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Network
open Network.Flow (Frame Sphere Fit Tuning Hulled Legal)
open Flow.Mark (Book Space Leg token)
open WordJet (Direction testNorm)
open QFTInfra.Foundation (Point radius)
open Reconcile.Dynamic (dual state)
open scoped Classical Matrix Topology

variable {κ : Type} {F : Frame κ} {q g : Sphere} {N : Tuning κ} {v : Flow.Family}
    {n k j m P : ℕ} {b : Book κ} {L : Space Direction →ₗ[Direction] Direction}

open Flow.Mark.Book (sphere)
open Current.Price (Comparison)
open Real (exp)
variable [Fintype κ] [DecidableEq κ]
    {W H E Z A D : ℝ} {T : ℕ} {X : Space Direction}
    {U : Space Direction →ₗ[Direction] Direction}

open Filter
open Meet (window PositiveScale)
open Real (log)
variable {l : Filter ℕ} {w : ℕ → ℝ} {a : ℤ}

theorem twice (hw : 1 ≤ W) (hA : 0 ≤ A) {u : ℝ} (hu : u ≤ exp (A*W)) :
    u+1 ≤ exp ((A+1)*W) := by
  have h₁ := zero_le_one.trans hw
  have h₂ : (2:ℝ) ≤ exp W := le_trans (by linarith only [hw]) (Real.add_one_le_exp _)
  rw [add_mul,one_mul,Real.exp_add]
  exact (add_le_add hu (Real.one_le_exp (mul_nonneg hA h₁))).trans
    ((mul_two _).ge.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le))

omit [DecidableEq κ] in
theorem charged (hA : 0 ≤ A) (hD : 0 ≤ D) (hw : 1 ≤ W)
    (hF : loss F 2 ≤ exp (1*W))
    (hj : (j:ℝ) ≤ A*W) (hh : 0 ≤ H) (hH : H ≤ exp (D*W)) :
    j*loss F (2*H)+1 ≤ exp ((A+(1+2*D)+1)*W) := by
  have hj' := (le_add_of_nonneg_right (a := (j:ℝ)) zero_le_one).trans
    ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hj))
  have hL : loss F (2*H) ≤ exp ((1+2*D)*W) := by
    have hn := zero_le_one.trans (Cost.one F)
    have ht : 0 ≤ loss F 2 := by unfold loss; positivity
    rw [show loss F (2*H) = loss F 2*H^2 by unfold loss; ring,
      add_mul,mul_assoc 2,Real.exp_add,two_mul,Real.exp_add,← sq]
    exact mul_le_mul hF (pow_le_pow_left₀ hh hH 2) (sq_nonneg _) (Real.exp_pos _).le
  have hx := zero_le_one.trans (Cost.one F)
  refine twice hw (by positivity) ?_
  rw [add_mul A,Real.exp_add]
  exact mul_le_mul hj' hL (by unfold loss; positivity) (Real.exp_pos _).le

omit [Fintype κ] [DecidableEq κ] in
theorem volume (ha : |(a:ℝ)| ≤ A*W) :
    (F.tone a).val^3 ≤ exp ((3*A*log F.period)*W) := by
  have hp := Real.log_pos F.period_gt
  rw [← Real.log_le_log_iff (pow_pos (F.tone a).property 3) (Real.exp_pos _),
    Real.log_pow,Real.log_exp]
  change (3:ℕ)*Real.log (F.period^a) ≤ _
  rw [Real.log_zpow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha) hp.le]

omit [DecidableEq κ] in
theorem pay (F : Frame κ) (hw : PositiveScale l w) (hA : 0 ≤ A) (hD : 0 ≤ D) (k M : ℕ) :
    ∃ m : ℕ, ∀ᶠ s in l, ∀ j : ℕ, (j:ℝ) ≤ A*window w s →
      ∀ H : ℝ, 0 ≤ H → H ≤ exp (D*window w s) → ∀ a : ℤ, |(a:ℝ)| ≤ A*window w s →
      (j*loss F (2*H)+1)*((k+1:ℝ)*((F.tone a).val^3*w s^m+w s^m)) ≤ w s^M := by
  let U := A+(1+2*D)+1
  let Y := 3*A*log F.period
  obtain ⟨m,hm⟩ := Cost.precision hw 1 (U+1+(Y+1)+M)
  refine ⟨m,?_⟩
  filter_upwards [hw.pos,hw.large,Cost.refund hw M,hm,Cost.fixed hw one_pos (loss F 2),
    Cost.fixed hw one_pos (k+1:ℝ)] with s hs hW hr hm hF hk j hj H hH hH₁ a ha
  have h₁ := charged hA hD hW hF hj hH hH₁
  have h₂ := twice hW (show 0 ≤ Y by unfold Y; have := Real.log_pos F.period_gt; positivity)
    (volume (F := F) ha)
  have ht : 0 < (F.tone a).val := (F.tone a).property
  rw [one_mul] at hm
  rw [← add_one_mul]
  refine (mul_le_mul h₁ (mul_le_mul hk (mul_le_mul h₂ hm (by positivity) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ hr
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold U Y
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
