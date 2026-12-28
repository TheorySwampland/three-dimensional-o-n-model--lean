module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Expectation

/-! Conditional cost after stopping. The second endpoint is a
sampled label, so the available bound is on its row sum. No
pointwise upper bound over both endpoints is imposed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory NonGaussian.Bridge Chain
open Scaling.Thermal.Length.Weak.Loss (damage damage_continuous)

variable {I E α β : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} (T : Finset α)
    (P : α → I) (y v : I) {M : ℝ}

theorem after (hq : 0 ≤ q) :
    loss G q T P y v ≤
      (∑ i ∈ T, response G q y (P i)) * ∑ j ∈ T, response G q v (P j) := by
  let f (i j : α) (r : I → ℝ) := response G q (P i) (P j) - response G r (P i) (P j)
  have hf (i j : α) : Continuous (f i j) := continuous_const.sub (continuous_response ..)
  have hp (i j : α) :
      2 * see G q y v (f i j) ≤
        response G q y (P i) * response G q v (P j) +
          response G q y (P j) * response G q v (P i) := by
    unfold f
    rw [see_sub G hq y v continuous_const (continuous_response ..), see_const G hq]
    exact Adaptive.loss_pair G hq y v (P i) (P j)
  have he : loss G q T P y v = ∑ i ∈ T, ∑ j ∈ T, see G q y v (f i j) := by
    refine (see_sum G hq y v T (f := fun i r => ∑ j ∈ T, f i j r)
      (fun i => continuous_finsetSum _ fun j _ => hf i j)).trans ?_
    exact Finset.sum_congr rfl fun i _ => see_sum G hq y v T (hf i)
  have h := Finset.sum_le_sum (s := T) fun i _ =>
    Finset.sum_le_sum (s := T) fun j _ => hp i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [he]
  linarith only [h]

theorem after_sum (hq : 0 ≤ q) (F : Finset β) (Q : β → I)
    (hu : ∀ i ∈ T, ∑ b ∈ F, response G q (P i) (Q b) ≤ M) :
    (∑ b ∈ F, loss G q T P y (Q b)) ≤
      (T.card:ℝ) * M * ∑ i ∈ T, response G q y (P i) := by
  refine (Finset.sum_le_sum fun b _ => after G T P y (Q b) hq).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => response_nonneg ..)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => le_trans (le_of_eq ?_) (hu i hi)
  exact Finset.sum_congr rfl fun _ _ => response_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
