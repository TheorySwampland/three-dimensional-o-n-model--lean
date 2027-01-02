module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A cubic count of the measured prefix pays for the two finite tails and the boundary sum. The rate of the requested decay is chosen before fixing the shell horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Meet (PositiveScale depth window)
open Filter Real
open scoped Topology

variable (ι : Type) [Fintype ι]

def need (A : ℝ) (M : ℕ) := A+M+4

theorem total_le (T : ℕ) {A ε : ℝ} (ha : 0 ≤ A) (he : 0 ≤ ε) :
    total ι T A ε ≤ 4*(2+Fintype.card ι : ℝ)*((T:ℝ)+1)^3*A*ε := by
  unfold total gross late
  have ht : (T:ℝ) ≤ T+1 := le_add_of_nonneg_right zero_le_one
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring)

theorem affordable {l : Filter ℕ} {w : ℕ → ℝ} (hw : PositiveScale l w)
    (A : ℝ) (t M : ℕ) :
    ∀ᶠ s in l, total ι (depth w t s) (exp (A*window w s))
      (exp (-need A M*window w s)) ≤ w s^M := by
  let K := 4*(2+Fintype.card ι : ℝ)*((t:ℝ)+2)^3
  have h := tendsto_exp_atTop.comp hw.window_top
  filter_upwards [h.eventually_ge_atTop K,hw.large,hw.upper_depth t,hw.pos] with s hK hl ht hs
  let W := window w s
  have hv : W ≤ exp W := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hn : (depth w t s:ℝ)+1 ≤ ((t:ℝ)+2)*exp W :=
    (by unfold W; linarith only [ht,hl] : (depth w t s:ℝ)+1 ≤ ((t:ℝ)+2)*W).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 3)
    (by positivity : 0 ≤ 4*(2+Fintype.card ι:ℝ))
  rw [mul_pow,← mul_assoc] at h₁
  have h₂ : 4*(2+Fintype.card ι:ℝ)*((depth w t s:ℝ)+1)^3 ≤ exp W*exp W^3 :=
    h₁.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  refine (total_le ι _ (exp_pos _).le (exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
      (exp_pos _).le).trans ?_)
  rw [← exp_natCast_mul,← exp_add,← exp_add,← exp_add,
    show w s^M = exp (M*log (w s)) by rw [exp_natCast_mul,exp_log hs],exp_le_exp]
  unfold W need window
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) M]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
