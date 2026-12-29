module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Basis.Tile
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic.Linarith

/-! The closure of a square consists of its two closed coordinate intervals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open Set
open Contact (openSquare)

theorem closure_square (z : ℂ) {r : ℝ} (hr : 0 < r) :
    closure (openSquare z r) =
      Complex.reProdIm (Icc (z.re-r) (z.re+r)) (Icc (z.im-r) (z.im+r)) := by
  have he : openSquare z r = Complex.reProdIm (Ioo (z.re-r) (z.re+r)) (Ioo (z.im-r) (z.im+r)) := by
    ext w
    rw [Complex.mem_reProdIm]
    change (|w.re-z.re| < r ∧ |w.im-z.im| < r) ↔
      ((z.re-r < w.re ∧ w.re < z.re+r) ∧ (z.im-r < w.im ∧ w.im < z.im+r))
    simp only [abs_lt]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
      exact ⟨⟨by linarith only [h₁], by linarith only [h₂]⟩,
        ⟨by linarith only [h₃], by linarith only [h₄]⟩⟩
  rw [he, Complex.closure_reProdIm, closure_Ioo (by linarith only [hr]),
    closure_Ioo (by linarith only [hr])]

theorem mem_closure_square {z w : ℂ} {r : ℝ} (hr : 0 < r) :
    w ∈ closure (openSquare z r) ↔ |w.re-z.re| ≤ r ∧ |w.im-z.im| ≤ r := by
  rw [closure_square z hr, Complex.mem_reProdIm]
  simp only [mem_Icc, abs_le]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
    exact ⟨⟨by linarith only [h₁], by linarith only [h₂]⟩,
      ⟨by linarith only [h₃], by linarith only [h₄]⟩⟩

theorem Tile.before_of_disjoint {P Q : Tile} (h : Disjoint (closure P.large) (closure Q.large)) :
    ∃ high, P.Before high Q ∨ Q.Before high P := by
  by_contra! hn
  have hx₁ : Q.z.re-2*Q.d ≤ P.z.re+2*P.d := le_of_not_gt (hn false).1
  have hx₂ : P.z.re-2*P.d ≤ Q.z.re+2*Q.d := le_of_not_gt (hn false).2
  have hy₁ : Q.z.im-2*Q.d ≤ P.z.im+2*P.d := le_of_not_gt (hn true).2
  have hy₂ : P.z.im-2*P.d ≤ Q.z.im+2*Q.d := le_of_not_gt (hn true).1
  let w : ℂ := ⟨max (P.z.re-2*P.d) (Q.z.re-2*Q.d), max (P.z.im-2*P.d) (Q.z.im-2*Q.d)⟩
  have hp : w ∈ closure P.large := by
    rw [Tile.large, closure_square P.z (mul_pos two_pos P.pos), Complex.mem_reProdIm]
    exact ⟨⟨le_max_left _ _, max_le (by linarith [P.pos]) hx₁⟩,
      ⟨le_max_left _ _, max_le (by linarith [P.pos]) hy₁⟩⟩
  have hq : w ∈ closure Q.large := by
    rw [Tile.large, closure_square Q.z (mul_pos two_pos Q.pos), Complex.mem_reProdIm]
    exact ⟨⟨le_max_right _ _, max_le hx₂ (by linarith [Q.pos])⟩,
      ⟨le_max_right _ _, max_le hy₂ (by linarith [Q.pos])⟩⟩
  exact Set.disjoint_left.mp h hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
