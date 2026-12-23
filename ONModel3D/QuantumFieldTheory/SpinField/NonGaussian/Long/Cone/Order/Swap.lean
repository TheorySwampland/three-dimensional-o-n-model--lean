module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Medium

/-! Exchange of the terminal window at one site. If the local legs and local marks are near a product with one factor for each leg, then the two terminal windows give proportional marks up to the square root of the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open Bridge Bridge.Chain
open Height.Wave (Space)
open scoped ENNReal

/-- The local legs a, b and marks kk, kf, ff are within η of the product values. -/
structure Close (η α A F a b kk kf ff : ℝ) : Prop where
  base : |a - A| ≤ η
  leg : |b - F| ≤ η
  base₂ : |kk - α*A*A| ≤ η
  mixed : |kf - α*A*F| ≤ η
  leg₂ : |ff - α*F*F| ≤ η

private theorem product {p P q Q K L η : ℝ} (hp : |p-P| ≤ η) (hq : |q-Q| ≤ η) (hP : |P| ≤ K)
    (hQ : |Q| ≤ L) (hη : η ≤ 1) : |p*q - P*Q| ≤ (L+1+K)*η := by
  have hq' : |q| ≤ L+1 := by
    have := abs_add_le (q-Q) Q
    rw [sub_add_cancel] at this
    linarith only [this,hq,hQ,hη]
  have he : p*q - P*Q = (p-P)*q + P*(q-Q) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hp hq' (abs_nonneg _) ((abs_nonneg _).trans hp)
  have h₂ := mul_le_mul hP hq (abs_nonneg _) ((abs_nonneg _).trans hP)
  linarith only [h₁,h₂]

/-- The scalar part of the exchange at one site. -/
theorem close_swap {c K η α A F a b kk kf ff X Y E : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hα : 0 ≤ α) (hα' : α ≤ K) (hA : c ≤ A) (hA' : A ≤ K) (hF : 0 ≤ F) (hF' : F ≤ K)
    (hη : 0 ≤ η) (h₁ : η ≤ 1) (h₂ : η ≤ c/2) (h : Close η α A F a b kk kf ff)
    (hX : 0 ≤ Y) (hE : 0 ≤ E)
    (hs : (a^2*X - a*b*Y - E*(a*kf - b*kk))^2 ≤ 2*a*E*Y*(2*a*b*kf - a^2*ff - b^2*kk)) :
    |X - F/A*Y| ≤ 4/c^2*(11*K^3+4*K^2/c) * Real.sqrt η * (Y+E) := by
  have hA₀ : 0 < A := hc.trans_le hA
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  set s := Real.sqrt η
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg η
  have hss : s*s = η := Real.mul_self_sqrt hη
  have hs₁ : s ≤ 1 := Real.sqrt_le_one.mpr h₁
  have hηs : η ≤ s := by nlinarith only [hss,hs₀,hs₁]
  have hK₃ : 1 ≤ K^3 := one_le_pow₀ hK
  have hKK : K ≤ K^3 := le_self_pow₀ hK three_ne_zero
  have aA : |A| ≤ K := abs_le.mpr ⟨by linarith only [hA₀,hK₀],hA'⟩
  have aF : |F| ≤ K := abs_le.mpr ⟨by linarith only [hF,hK₀],hF'⟩
  have cube {p r : ℝ} (hp : |p| ≤ K) (hr : |r| ≤ K) : |α*p*r| ≤ K^3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hα]
    calc α * |p| * |r| ≤ K*K*K := by gcongr
      _ = K^3 := by ring
  have t₁ := product h.base h.mixed aA (cube aA aF) h₁
  have t₂ := product h.leg h.base₂ aF (cube aA aA) h₁
  have t₃ := product h.leg h.mixed aF (cube aA aF) h₁
  have t₄ := product h.base h.leg₂ aA (cube aF aF) h₁
  have hu : (K^3+1+K)*η ≤ 3*K^3*η := by
    refine mul_le_mul_of_nonneg_right ?_ hη
    linarith only [hK₃,hKK]
  have θ : |a*kf - b*kk| ≤ 6*K^3*η := by
    have he : a*kf - b*kk = (a*kf - A*(α*A*F)) - (b*kk - F*(α*A*A)) := by ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith only [t₁,t₂,hu])
  have θ' : |b*kf - a*ff| ≤ 6*K^3*η := by
    have he : b*kf - a*ff = (b*kf - F*(α*A*F)) - (a*ff - A*(α*F*F)) := by ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith only [t₃,t₄,hu])
  have ha := abs_le.mp h.base
  have hb := abs_le.mp h.leg
  have ha₀ : c/2 ≤ a := by linarith only [ha.1,hA,h₂]
  have ha₁ : a ≤ 2*K := by linarith only [ha.2,hA',h₁,hK]
  have hb₁ : |b| ≤ 2*K := abs_le.mpr ⟨by linarith only [hb.1,hF,h₁,hK],by linarith only [hb.2,hF',h₁,hK]⟩
  have hap : 0 < a := (half_pos hc).trans_le ha₀
  have hδ : 2*a*b*kf - a^2*ff - b^2*kk ≤ 24*K^4*η := by
    have he : 2*a*b*kf - a^2*ff - b^2*kk = a*(b*kf-a*ff) + b*(a*kf-b*kk) := by ring
    rw [he]
    have u₁ : a*(b*kf-a*ff) ≤ 2*K*(6*K^3*η) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans θ') hap.le).trans
        (mul_le_mul_of_nonneg_right ha₁ (by positivity))
    have u₂ : b*(a*kf-b*kk) ≤ 2*K*(6*K^3*η) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hb₁ θ (abs_nonneg _) (by positivity)
    linarith only [u₁,u₂]
  have hz : |a^2*X - a*b*Y - E*(a*kf - b*kk)| ≤ 5*K^3*s*(Y+E) := by
    refine abs_le_of_sq_le_sq (hs.trans ?_) (by positivity)
    have v₁ : 2*a*E*Y*(2*a*b*kf - a^2*ff - b^2*kk) ≤ 2*(2*K)*E*Y*(24*K^4*η) := by
      refine (mul_le_mul_of_nonneg_left hδ (by positivity)).trans ?_
      gcongr
    have v₂ : 4*(E*Y) ≤ (Y+E)^2 := by nlinarith only [sq_nonneg (Y-E)]
    have v₃ : 24*K^5*η ≤ 25*K^6*η := by
      have : K^5 ≤ K^6 := pow_le_pow_right₀ hK (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right this hη,mul_nonneg (pow_nonneg hK₀.le 6) hη]
    calc _ ≤ 2*(2*K)*E*Y*(24*K^4*η) := v₁
      _ = 24*K^5*η*(4*(E*Y)) := by ring
      _ ≤ 25*K^6*η*(Y+E)^2 := by gcongr
      _ = (5*K^3*s*(Y+E))^2 := by rw [← hss]; ring
  have hw : |a^2*X - a*b*Y| ≤ 11*K^3*s*(Y+E) := by
    have he : a^2*X - a*b*Y = (a^2*X - a*b*Y - E*(a*kf - b*kk)) + E*(a*kf-b*kk) := by ring
    have hm : |E*(a*kf-b*kk)| ≤ 6*K^3*s*(Y+E) := by
      rw [abs_mul,abs_of_nonneg hE]
      calc E*|a*kf-b*kk| ≤ E*(6*K^3*s) := by
            gcongr
            exact θ.trans (by gcongr)
        _ ≤ 6*K^3*s*(Y+E) := by nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg hK₀.le 3) hs₀) hX]
    rw [he]
    exact (abs_add_le _ _).trans (by linarith only [hz,hm])
  have hq : |b - a*(F/A)| ≤ 2*K*s/c := by
    have he : b - a*(F/A) = ((b-F)*A - (a-A)*F)/A := by field_simp; ring
    rw [he,abs_div,abs_of_pos hA₀]
    have hn : |(b-F)*A - (a-A)*F| ≤ 2*K*s := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul]
      have w₁ := mul_le_mul (h.leg.trans hηs) aA (abs_nonneg _) hs₀
      have w₂ := mul_le_mul (h.base.trans hηs) aF (abs_nonneg _) hs₀
      linarith only [w₁,w₂]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hc hA).trans
      (div_le_div_of_nonneg_right hn hc.le)
  have ht : a^2 * |X - F/A*Y| ≤ (11*K^3+4*K^2/c)*s*(Y+E) := by
    have he : a^2*(X - F/A*Y) = (a^2*X - a*b*Y) + a*(b-a*(F/A))*Y := by ring
    rw [show a^2 * |X - F/A*Y| = |a^2*(X - F/A*Y)| by rw [abs_mul,abs_of_nonneg (sq_nonneg a)],he]
    refine (abs_add_le _ _).trans ?_
    have hm : |a*(b-a*(F/A))*Y| ≤ 4*K^2/c*s*(Y+E) := by
      rw [abs_mul,abs_mul,abs_of_pos hap,abs_of_nonneg hX]
      calc a * |b-a*(F/A)| * Y ≤ (2*K)*(2*K*s/c)*(Y+E) := by
            gcongr
            exact le_add_of_nonneg_right hE
        _ = 4*K^2/c*s*(Y+E) := by ring
    linarith only [hw,hm]
  have hd : c^2/4 ≤ a^2 := by nlinarith only [ha₀,hc]
  have hg : c^2/4 * |X - F/A*Y| ≤ (11*K^3+4*K^2/c)*s*(Y+E) :=
    (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans ht
  calc |X - F/A*Y| = 4/c^2 * (c^2/4 * |X - F/A*Y|) := by field_simp
    _ ≤ 4/c^2*((11*K^3+4*K^2/c)*s*(Y+E)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
