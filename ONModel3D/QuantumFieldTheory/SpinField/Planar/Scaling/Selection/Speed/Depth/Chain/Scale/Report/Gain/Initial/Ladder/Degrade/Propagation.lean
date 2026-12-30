module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Stack
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The grid can be fixed before the signals. A linear bound
in their size propagates through the entire finite tower, with a cost
depending only on its depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade

open MeasureTheory
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Recovery.Letter
open Recovery.Layer.Band.Tree (group)
open Piece (Heights Vector rule)
open Quantize (Plan)
open UniqueCFT.Report (Law)
open scoped Classical

variable {q r n : ℕ} {Δ m δ M : ℝ} {X H : Type} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] {P : Plan H (volume : Measure (Heights q))}
    (u : Order q r) {e : Tag.Gain}

def signal (Δ : ℝ) (f : Word X n → Vector q r) :
    ∀ k : ℕ, Word X (span n k) → Vector q r
  | 0 => f
  | k+1 => fun w => join u Δ fun d => signal Δ f k (group X 1 (span n k) w d)

theorem join_le (hΔ : Δ < 3/4) (hM : 1 ≤ M) {x : Branch → Vector q r}
    (h : ∀ d, 1 + ‖x d‖ ≤ M) : 1 + ‖join u Δ x‖ ≤ 100*M := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hf : |factor Δ| ≤ 1 := by
    have ha : (3:ℝ)^Δ ≤ 3 := Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
    rw [factor,abs_of_nonneg (by positivity)]
    linarith only [ha]
  have hx : ‖join u Δ x‖ ≤ 27*M := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [join,Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hf).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => M) fun d _ => ?_).trans_eq ?_
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans ((le_add_of_nonneg_left zero_le_one).trans (h _))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,box_card,nsmul_eq_mul]
    norm_num
  linarith

def Good (P : Plan H (volume : Measure (Heights q))) (m δ M : ℝ)
    (x : Vector q r) (p : Law (Alphabet P r)) : Prop :=
  1 + ‖x‖ ≤ M ∧ ∑ a, |p.mass a - (rule P r m x).mass a| ≤ δ*M

theorem next_good (hΔ : Δ < 3/4) (hm : 0 < m) (he : e.val ≤ δ)
    (hp : Accurate P r m δ) (hM : 1 ≤ M) {x : Branch → Vector q r}
    {p : Branch → Law (Alphabet P r)} (h : ∀ d, Good P m δ M (x d) (p d)) :
    Good P m δ (100*M) (join u Δ x) ((Law.array p).bind (parent P u hΔ e)) := by
  have hδ := e.pos.le.trans he
  refine ⟨join_le u hΔ hM fun d => (h d).1,(parent_error P u hΔ e hm x p).trans ?_⟩
  refine (add_le_add le_rfl (Finset.sum_le_sum fun d _ =>
    add_le_add ((hp (x d)).trans (mul_le_mul_of_nonneg_left (h d).1 hδ)) (h d).2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,box_card,nsmul_eq_mul]
  norm_num
  linarith only [he,hδ,le_mul_of_one_le_right hδ hM]

theorem grow_good (hΔ : Δ < 3/4) (hm : 0 < m) (he : e.val ≤ δ)
    (hp : Accurate P r m δ) (hM : 1 ≤ M) (f : Word X n → Vector q r)
    (K : Word X n → Law (Alphabet P r)) (S : X → Prop)
    (h : ∀ x, (∀ d, S (x d)) → Good P m δ M (f x) (K x)) :
    ∀ k (w : Word X (span n k)), (∀ d, S (w d)) →
      Good P m δ (100^k*M) (signal u Δ f k w) (grow K (parent P u hΔ e) k w) := by
  intro k
  induction k with
  | zero =>
    intro w hw
    rw [pow_zero,one_mul]
    exact h w hw
  | succ k ih =>
    intro w hw
    rw [pow_succ',mul_assoc]
    exact next_good u hΔ hm he hp
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM)
      (x := fun d => signal u Δ f k (group X 1 (span n k) w d))
      (p := fun d => grow K (parent P u hΔ e) k (group X 1 (span n k) w d))
      fun d => ih _ (fun _ => hw _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade
end
