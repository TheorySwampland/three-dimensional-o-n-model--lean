module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Estimate

/-! Turn a signed truncation into a positive reference conditional row. A small floor keeps every conditioning atom available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Finset WordJet
open Magnetic.Word.Switch (Record error loss Bound)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

def gap (u v : Ω → ℝ) := ∑ x, |u x - v x|

def mass (u a : Ω → ℝ) := fun x => u x * a x

theorem triangle (u v w : Ω → ℝ) : gap u w ≤ gap u v + gap v w := by
  rw [gap,gap,gap,← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le ..

theorem symmetric (u v : Ω → ℝ) : gap u v = gap v u :=
  sum_congr rfl fun _ _ => abs_sub_comm ..

def positive (q : Record Y I J) (c : Y × I → ℝ) (hδ : 0 < δ) : Record Y I J where
  full x := q.full x * (|c (x.1,x.2.1)|+δ)
  base y := ∑ i, q.fresh (y,i) * (|c (y,i)|+δ)
  fresh x := q.fresh x * (|c x|+δ)
  past x := ∑ i, q.full (x.1,i,x.2) * (|c (x.1,i)|+δ)
  nonneg x := mul_nonneg (q.nonneg _) (add_nonneg (abs_nonneg _) hδ.le)
  pos y := by
    refine lt_of_lt_of_le (mul_pos (q.pos y) hδ) ?_
    rw [← q.bottom, sum_mul]
    exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg _)) (q.fresh_nonneg _)
  left y i := by simp only [← sum_mul,q.left]
  right _ _ := rfl
  bottom _ := rfl

theorem negative (hd : 1 ≤ d) (x : ℝ) : |x|-x ≤ loss d x ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,sub_self]
    exact sq_nonneg _
  rw [abs_of_neg (lt_of_not_ge hx)]
  have h₁ : 1 ≤ |2*(x-1)| := le_trans (by linarith : (1:ℝ) ≤ -(2*(x-1))) (neg_le_abs _)
  have h₂ : |2*(x-1)| ≤ loss d x :=
    le_self_pow₀ h₁ (by omega)
  exact le_trans (by linarith only [neg_le_abs (2*(x-1))] : -x-x ≤ |2*(x-1)|)
    (h₂.trans (le_self_pow₀ (h₁.trans h₂) (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
