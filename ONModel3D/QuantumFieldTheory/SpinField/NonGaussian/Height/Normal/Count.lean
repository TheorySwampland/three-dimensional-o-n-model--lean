module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Tangent

/-! A fixed word determines the arrival sites and their times. Only the
coefficient of the selected wave is integrated. Tied times are
admitted because their arrival positions agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open Wave MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

variable {ι : Type*} {T : Finset ι} {x y : ι → Space} {time : ι → ℕ}
    {A K D r d c L a θ : ℝ} {o : Space} {n : ℕ} {F : Space → ℝ}

theorem allowed (h : Variation F n a) (ha : a ≤ 1) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hy : ∀ i ∈ T, ‖y i - x i‖ ≤ K*r)
    (ht : ∀ i ∈ T, ∀ j ∈ T, time i = time j → y i = y j)
    {i : ι} (hi : i ∈ T)
    (he : ∀ j ∈ T, time j < time i → F (y j) ≤ F (x i) + A*r*‖fderiv ℝ F (x i)‖) :
    direction (fderiv ℝ F (x i)) ∈ Angle.allowed T x time (A+3*K) (2/(2:ℝ)^n) r i := by
  intro j hj hjt
  rcases hjt.eq_or_lt with heq|hl
  · have hp := hy i hi
    rw [ht i hi j hj heq.symm] at hp
    refine (normal_distance _ _).trans ?_
    have hpos : 0 ≤ 2/(2:ℝ)^n * ‖x j - x i‖^2 := by positivity
    have hu := hy j hj
    rw [norm_sub_rev] at hu
    linarith only [norm_sub_le_norm_sub_add_norm_sub (x j) (y j) (x i),hp,hu,
      mul_nonneg hK hr,mul_nonneg hA hr,hpos]
  · exact tangent h ha hr hK hA (hy j hj) (he j hj hl)

def rate (D c L A K : ℝ) := Angle.countConstant D c (4*L) * normalCost * (1+(A+3*K))

theorem rate_pos (hD : 0 ≤ D) (hc : 0 < c) (hL : 0 ≤ L) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    0 < rate D c L A K :=
  mul_pos (mul_pos (Angle.countConstant_pos hD hc (by positivity)) normalCost_pos) (by positivity)

theorem count {E : ι → Set Coeff}
    (h : Variation F (n+1) a) (hc' : Continuous (fderiv ℝ F)) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hθ : 0 < θ) (hsmall : 12*θ ≤ 1/10)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hD : 0 ≤ D) (hc : 0 < c)
    (hr : 0 < r) (hrd : r ≤ d) (hd : d ≤ L*(2:ℝ)^(n+1))
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c*r ≤ dist (x i) (x j))
    (hball : ∀ i ∈ T, dist (x i) o ≤ D*d)
    (hy : ∀ i ∈ T, ‖y i - x i‖ ≤ K*r)
    (ht : ∀ i ∈ T, ∀ j ∈ T, time i = time j → y i = y j)
    (he : ∀ i ∈ T, ∀ u ∈ E i, ∀ j ∈ T, time j < time i →
      (F ∘ phi u θ (2^(n+1))) (y j) ≤ (F ∘ phi u θ (2^(n+1))) (x i) +
        A*r*‖fderiv ℝ (F ∘ phi u θ (2^(n+1))) (x i)‖) :
    ∑ i ∈ T, law (E i) ≤ ENNReal.ofReal (rate D c L A K / θ^2 * (d/r)^2) := by
  have hB : 2/(2:ℝ)^n * d ≤ 4*L := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [pow_succ] at hd
    linarith only [hd]
  have hp := normalCost_pos
  let hu (i : ι) (u : Coeff) := direction (fderiv ℝ (F ∘ phi u θ (2^(n+1))) (x i))
  refine (Angle.count (time := time) (E := E) (n := hu) (by positivity : 0 ≤ A+3*K) (by positivity) hD hc hB hr hrd
    hsep hball (by positivity : 0 ≤ normalCost / θ^2) ?_ ?_).trans_eq ?_
  · intro i _ S hS
    exact density h.diff hc' h.pos hθ (by linarith only [hsmall]) (by positivity) (x i) S hS
  · intro i hi u he'
    exact allowed (h.step ha u hθ.le hsmall) (by linarith only [ha',hsmall]) hA hK hr.le
      hy ht hi (he i hi u he')
  · unfold rate
    congr 1
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end
