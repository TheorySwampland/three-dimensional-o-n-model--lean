module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Price

/-! A crossed ordinary edge leaves a six-point function. Exchanging
against one long ordinary edge keeps both narrow factors in that
six-point function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

variable {I : Type}

variable {A : Table I} {P Q T U : I × I} {a b' c K L R : ℝ}

theorem six_cost (h : Price a b' c K L R) (hc : Costs A P Q T U a b' c K L R)
    {s t : I} (hs : s ∈ [U.1,U.2]) (ht : t ∈ [T.1,T.2])
    (hp : 0 ≤ f A P Q) (hq : 0 ≤ f A P (Q.1,t)) (hj : 0 ≤ j A P s Q t)
    (hr : Rearrange A P s Q t) :
    a * j A P s Q t ≤ 2*K*L*R := by
  have hd := hc.charge t ht s hs
  have h₁ : a * (f A P Q * f A (P.1,s) (Q.1,t)) ≤ c*L*R := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd.close_far hp) h.near.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hc.direct h.far.le]
  have h₂ : a * (f A P (Q.1,t) * f A (P.1,s) Q) ≤ c*L*R := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd.remote hq) h.near.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hd.close h.right.le]
  unfold Rearrange at hr
  have h₃ : a * (j A P s Q t * g A P.1 Q.1) ≤ 2*c*L*R := by
    linarith only [mul_le_mul_of_nonneg_left hr h.near.le, h₁,h₂]
  apply le_of_mul_le_mul_left _ h.far
  refine (mul_le_mul_of_nonneg_right hc.outer (mul_nonneg h.near.le hj)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₃ h.ratio.le]

theorem lower_error (h : Price a b' c K L R) (hc : Costs A P Q T U a b' c K L R)
    (hd : Down A P Q T U)
    (hp : 0 ≤ f A P Q)
    (h₆ : ∀ u ∈ [T.1,T.2], ∀ i ∈ [U.1,U.2], 0 ≤ f A P (Q.1,u) ∧
      0 ≤ j A P i Q u ∧ Rearrange A P i Q u) :
    a * (f A P T * f A Q U - b A P Q T U) ≤ 8*K*b'*L*R := by
  have hu (u v i k : I) (hu : u ∈ [T.1,T.2]) (hv : v ∈ [T.1,T.2])
      (hi : i ∈ [U.1,U.2]) (hk : k ∈ [U.1,U.2]) :
      a * (g A u i * j A P k Q v) ≤ 2*K*b'*L*R := by
    obtain ⟨hq,hj,hr⟩ := h₆ v hv k hk
    have hs := six_cost h hc hk hv hp hq hj hr
    rw [mul_left_comm]
    exact (mul_le_mul (hc.inter u hu i hi) hs (mul_nonneg h.near.le hj) h.middle.le).trans_eq
      (by ring)
  unfold Down at hd
  linarith only [mul_le_mul_of_nonneg_left hd h.near.le,
    hu T.1 T.2 U.1 U.2 (by simp) (by simp) (by simp) (by simp),
    hu T.1 T.2 U.2 U.1 (by simp) (by simp) (by simp) (by simp),
    hu T.2 T.1 U.1 U.2 (by simp) (by simp) (by simp) (by simp),
    hu T.2 T.1 U.2 U.1 (by simp) (by simp) (by simp) (by simp)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
