module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Average

/-! Relative clock moments on the same finite graph. The two
normalizations are by the actual cardinality of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge
open Scaling.Thermal.Length.Arrival (four four_nonneg)

open NonGaussian.Bridge.Chain (see)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Graph I E} {q : I → ℝ} {D B : Finset α} {P : α → I}
    {K g b C : ℝ} (h : Local G q D P B K g b)

namespace Local
include h

theorem normalized (x y : I) :
    b / ((D.card:ℝ) * g) * pairs G q D P x y ≤ cost K * diagonal G q D P x y := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos h.card_pos h.positive), mul_comm b]
  exact (h.bound x y).trans_eq (by ring)

theorem absorb (x y : I) (hC : 0 ≤ C)
    (hm : second G q D P x y ≤ C * (D.card:ℝ) * b *
      (diagonal G q D P x y + b / ((D.card:ℝ) * g) * pairs G q D P x y)) :
    second G q D P x y ≤ C * (1 + cost K) * (D.card:ℝ) * b * diagonal G q D P x y :=
  hm.trans ((mul_le_mul_of_nonneg_left (add_le_add_right (h.normalized x y) _)
    (mul_nonneg (mul_nonneg hC h.card_pos.le) h.double.le)).trans_eq (by ring))

theorem relative (x y : I) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hm : second G q D P x y ≤ C * (D.card:ℝ) * b *
      (diagonal G q D P x y + b / ((D.card:ℝ) * g) * pairs G q D P x y)) :
    let Z (r : I → ℝ) := ((D.card:ℝ) * b)⁻¹ * clock q D P r
    pairs G q D P x y / ((D.card:ℝ)^2 * g) + see G q x y (fun r => Z r ^ 2) ≤
      2 * (cost K + C * (1 + cost K)) * see G q x y Z := by
  have hn := h.card_pos
  have hg := h.positive
  have hb := h.double
  have ha : pairs G q D P x y / ((D.card:ℝ)^2 * g) ≤
      cost K * (diagonal G q D P x y / ((D.card:ℝ) * b)) := by
    field_simp
    linarith only [h.bound x y]
  have hs : (((D.card:ℝ) * b)⁻¹)^2 * second G q D P x y ≤
      C * (1 + cost K) * (diagonal G q D P x y / ((D.card:ℝ) * b)) := by
    field_simp
    linarith only [h.absorb x y hC hm]
  dsimp only
  simp only [mul_pow, Chain.see_mul, first_moment G q D P x y hq]
  unfold second at hs
  exact (add_le_add ha hs).trans_eq (by ring)

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
