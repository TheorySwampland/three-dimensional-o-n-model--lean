module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Price

/-! For the upper bound, exchange one of the close legs before removing
the other one. In particular an edge joining the other two scales
cannot lose the narrow-pair factor of the near group. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

variable {I : Type}

variable {A : Table I} {P Q T U : I × I} {a b' c K L R : ℝ}

private theorem rest (h : Price a b' c K L R) (hs : Signs A P T U)
    (hm : Moves A P Q T U) (hc : UpperCost A P Q T U a b' K L R)
    (w i : I) (hw : w ∈ [U.1,U.2]) (hi : i ∈ [U.1,U.2]) :
    f A P (T.1,w) * j A Q P.1 T i ≤ 3 * b' * L * R := by
  have h₁ := (mul_le_mul_of_nonneg_left hc.right (hs.wide i hi)).trans
    (mul_le_mul_of_nonneg_right ((hc.small i hi).trans h.ordered) h.right.le)
  have aux (t : I) (ht : t ∈ [T.1,T.2]) (q : ℝ) (hq : q ≤ R) :
      g A P.1 t * q ≤ a * R :=
    (mul_le_mul_of_nonneg_left hq (hs.narrow t ht)).trans
      (mul_le_mul_of_nonneg_right (hc.pair t ht) h.right.le)
  have h₂ := aux T.1 (by simp) _ (hc.both T.2 (by simp) i hi).2
  have h₃ := aux T.2 (by simp) _ (hc.both T.1 (by simp) i hi).2
  have hj : j A Q P.1 T i ≤ 3 * a * R := by
    apply le_trans (hm.other i hi)
    linarith only [h₁,h₂,h₃]
  refine (mul_le_mul_of_nonneg_left hj (hs.left w hw)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (hc.left w hw) h.right.le]

private theorem straight (h : Price a b' c K L R) (hs : Signs A P T U)
    (hm : Moves A P Q T U) (hc : UpperCost A P Q T U a b' K L R) :
    f A P T * j A Q P.1 U T.1 ≤
      g A P.1 T.1 * (f A P T * f A Q U) + 2*b'*L*R := by
  have aux (i : I) (hi : i ∈ [U.1,U.2]) (q : ℝ) (hq : q ≤ R) :
      g A P.1 i * q ≤ b' * R :=
    (mul_le_mul_of_nonneg_left hq (hs.wide i hi)).trans
      (mul_le_mul_of_nonneg_right (hc.small i hi) h.right.le)
  have h₁ := aux U.1 (by simp) _ (hc.both T.1 (by simp) U.2 (by simp)).1
  have h₂ := aux U.2 (by simp) _ (hc.both T.1 (by simp) U.1 (by simp)).1
  have hj : j A Q P.1 U T.1 ≤ g A P.1 T.1 * f A Q U + 2*b'*R := by
    apply le_trans hm.straight
    linarith only [h₁,h₂]
  refine (mul_le_mul_of_nonneg_left hj hs.near).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc.near (mul_pos h.middle h.right).le]

theorem upper_error (h : Price a b' c K L R) (hs : Signs A P T U)
    (hm : Moves A P Q T U) (hc : UpperCost A P Q T U a b' K L R) :
    a * (b A P Q T U - f A P T * f A Q U) ≤ 8*K*b'*L*R := by
  have hu := hm.main
  unfold Up at hu
  have ha := rest h hs hm hc U.1 U.2 (by simp) (by simp)
  have hb := rest h hs hm hc U.2 U.1 (by simp) (by simp)
  have he : g A P.1 T.1 * (b A P Q T U - f A P T * f A Q U) ≤ 8*b'*L*R := by
    linarith only [hu, ha, hb, straight h hs hm hc]
  rcases le_total (b A P Q T U - f A P T * f A Q U) 0 with hle | hle
  · exact (mul_nonpos_of_nonneg_of_nonpos h.near.le hle).trans
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.ratio.le)
        h.middle.le) h.left.le) h.right.le)
  refine (mul_le_mul_of_nonneg_right hc.inner hle).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he h.ratio.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
