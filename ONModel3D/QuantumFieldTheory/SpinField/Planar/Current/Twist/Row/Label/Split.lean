module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Relative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Average

/-! Split two coincident labels on a small block. Apply the
background comparison with the local anchor as the second endpoint.
The price of the distant endpoint is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian.Bridge
open Scaling.Thermal.Length.Arrival (four four_nonneg)
open Diagonal (Local cost cost_pos foldCost foldCost_pos)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Graph I E} {q : I → ℝ} {P : α → I} {D B : Finset α}
    {k g b m C T : ℝ} {i u : α} {v w : I}

def ratio (k g b : ℝ) := cost k * g / b

theorem ratio_pos (hk : 1 ≤ k) (hg : 0 < g) (hb : 0 < b) :
    0 < ratio k g b := div_pos (mul_pos (cost_pos hk) hg) hb

theorem rows (h : Local G q D P B k g b) (v w : I) :
    pairs G q D P v w ≤ ratio k g b * D.card * diagonal G q D P v w := by
  rw [ratio, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h.double,
    mul_right_comm (cost k) g]
  exact h.bound v w

theorem apart (h : Local G q D P B k g b) (hm : 0 < m) (hT : 0 ≤ T)
    (hi : i ∈ D) (hu : u ∈ D)
    (hl : ∀ j ∈ D, m ≤ response G q w (P j))
    (hi' : response G q w (P i) ≤ C*m) (hu' : response G q w (P u) ≤ C*m)
    (hi₀ : four G v w (P i) (P i) q ≤ T) (hu₀ : four G v w (P u) (P u) q ≤ T) :
    four G v w (P i) (P u) q ≤ ratio k g b * C * T := by
  have hn := h.card_pos
  have hp := h.positive
  have hk := h.pos
  have hb := h.double
  have hf := foldCost_pos h.one
  have hs : (D.card:ℝ)*m ≤ ∑ j ∈ D, response G q w (P j) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hl
  have hc := Diagonal.Local.compare h v ((mul_pos hn hm).trans_le hs) hi hu
  have hh := (mul_le_mul_of_nonneg_left hs (mul_nonneg
    (four_nonneg G v w (P i) (P u) q) hb.le)).trans hc

  have he := hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul hi₀ hu' (response_nonneg ..) hT)
      (mul_le_mul hu₀ hi' (response_nonneg ..) hT)) (by positivity))
  rw [ratio, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hb]
  apply le_of_mul_le_mul_right _ (mul_pos hn hm)
  exact he.trans_eq (by unfold cost; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
