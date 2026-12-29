module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic clearance of both interpolated shoulders. A tangent
at the inner node controls the whole segment, including the tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord

open Set

variable {f p : ℝ → ℝ} {d K L t M x y z : ℝ}

theorem Control.between (h : Control f p d K L) (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M)
    (ht : 0 < t) (htd : t ≤ d) (hd : d ≤ L)
    (hx : x ∈ Icc (-d) d) (hy : y ∈ Icc (-d) d) (he : |x-y| = t/2)
    (hz : z ∈ uIcc x y) :
    line f L t (-M) x y z + (1+K)*t^2/L ≤ f z ∧
      f z + (1+K)*t^2/L ≤ line f L t M x y z := by
  have hL := (ht.trans_le htd).trans_le hd
  have hne : x ≠ y := sub_ne_zero.mp (abs_pos.mp (he.symm ▸ half_pos ht))
  let B := (1+K)*t^2/L
  have hb : 0 ≤ B := by unfold B; positivity
  have herr (w : ℝ) (hw : w ∈ uIcc x y) :
      |f w - f x - p x*(w-x)| ≤ B := by
    have hl := (abs_sub_left_of_mem_uIcc hw).trans
      ((abs_sub_comm y x).le.trans he.le)
    refine (h.error x hx w (uIcc_subset_Icc hx hy hw)).trans ?_
    have hu : (w-x)^2 ≤ t^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hl.trans (half_le_self ht.le)) _
    refine (mul_le_mul_of_nonneg_left hu (div_nonneg hK hL.le)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)) hL.le
  have hleft : 4*B ≤ M*t^2/L := by
    exact (show 4*B = (4*(1+K))*t^2/L by unfold B; ring).le.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hM,hK] : 4*(1+K) ≤ M) (sq_nonneg _)) hL.le)
  have hright : 4*B ≤ M*(t/2)^2/L := by
    exact (show 4*B = (16*(1+K))*(t/2)^2/L by unfold B; ring).le.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM (sq_nonneg _)) hL.le)
  have hy' := abs_le.mp (herr y right_mem_uIcc)
  have hz' := abs_le.mp (herr z hz)
  have lo : line f L t (-M) x y z ≤ f x-2*B + p x*(z-x) := by
    rw [line]
    refine affine_le ?_ ?_ hz
    · rw [neg_mul,neg_div]
      linarith only [hleft,hb]
    change line f L t (-M) x y y ≤ _
    rw [line_right _ _ _ _ hne,neg_mul,neg_div]
    linarith only [hy'.2,hright,hb]
  have hi : f x+2*B + p x*(z-x) ≤ line f L t M x y z := by
    rw [line]
    refine affine_le ?_ ?_ hz
    · linarith only [hleft,hb]
    change _ ≤ line f L t M x y y
    rw [line_right _ _ _ _ hne]
    linarith only [hy'.1,hright,hb]
  change _ + B ≤ _ ∧ _ + B ≤ _
  constructor <;> linarith only [lo,hi,hz'.1,hz'.2]
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord
end
