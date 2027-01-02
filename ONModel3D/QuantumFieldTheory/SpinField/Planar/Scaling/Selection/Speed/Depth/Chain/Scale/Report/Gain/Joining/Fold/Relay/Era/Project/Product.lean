module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Split
import Mathlib.Tactic.Ring

/-! Compare a measured matrix product with its projection. Only the row after folding must intertwine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project

open Finset
open scoped Classical

variable {κ ι : Type} [Fintype κ] [Fintype ι] {m k : ℕ} {A δ G H : ℝ}
    (P : ι × κ → ℝ)

/-- Move the summation over a column through a finite matrix. -/
theorem regroup {ι : Type} [Fintype ι] (u : ι → ℝ) (T : ι → κ → ℝ) (v : κ → ℝ) :
    (∑ a, u a * ∑ b, T a b * v b) = ∑ b, (∑ a, u a * T a b) * v b := by
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => (sum_mul ..).symm

def capacity (κ ι : Type) [Fintype κ] [Fintype ι] (G H : ℝ) :=
  ((Fintype.card κ:ℝ) + Fintype.card ι * H) * G

theorem product (a : ι) (M : κ → κ → ℝ) (v : κ → ℝ) (W u : ι → ℝ)
    (hw : ∀ c, |W c| ≤ H*A)
    (hp : ∀ b, |(∑ c, W c * P (c,b)) - ∑ i, P (a,i) * M i b| ≤ G*δ)
    (hv : ∀ b, |v b| ≤ A)
    (hu : ∀ c, |(∑ b, P (c,b) * v b) - u c| ≤ G*δ) :
    |(∑ i, P (a,i) * ∑ b, M i b * v b) - ∑ c, W c * u c| ≤ capacity κ ι G H * A * δ := by
  have hr : |(∑ i, P (a,i) * ∑ b, M i b * v b) -
      ∑ c, W c * ∑ b, P (c,b) * v b| ≤ Fintype.card κ * (G*δ*A) := by
    rw [regroup (fun i => P (a,i)) M v,regroup W (fun c b => P (c,b)) v,
      ← sum_sub_distrib,← nsmul_eq_mul,← card_univ,← sum_const]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b _ => ?_)
    rw [← sub_mul,abs_mul,abs_sub_comm]
    exact mul_le_mul (hp b) (hv b) (abs_nonneg _) ((abs_nonneg _).trans (hp b))
  have hl : |(∑ c, W c * ∑ b, P (c,b) * v b) - ∑ c, W c * u c| ≤
      Fintype.card ι * (H*A*(G*δ)) := by
    rw [← sum_sub_distrib,← nsmul_eq_mul,← card_univ,← sum_const]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun c _ => ?_)
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (hw c) (hu c) (abs_nonneg _) ((abs_nonneg _).trans (hw c))
  exact (abs_sub_le _ _ _).trans ((add_le_add hr hl).trans_eq (by unfold capacity; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project
end
