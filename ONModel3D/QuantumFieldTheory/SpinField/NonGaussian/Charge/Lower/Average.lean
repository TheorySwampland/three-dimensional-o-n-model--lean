module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower.Leg

/-! Average the exchange inequality over two different subboxes.
The Wick loss is bounded by the total loss on the full magnetic box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {R M : ℕ} {D E : Finset Site}

def productCov (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (D E : Finset Site) : ℝ :=
  cov ν (square ν R) (fun σ => average ν R D σ * average ν R E σ)

theorem sum_mixed_sub (hν : IsFreeBoundaryState β ν) (hs : Separated ν M R D E) :
    (∑ x ∈ D, ∑ y ∈ E, (mixed ν R x y - kernel ν (x-y))) =
    4 * (mass ν R / (box R).card) * D.card * E.card * productCov ν R D E := by
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr hs.left_pos
  have he : 0 < (E.card : ℝ) := Nat.cast_pos.mpr hs.right_pos
  have hb := scale_pos hν R
  rw [productCov,cov_square_average_mul hν,← scale_sq hν,mul_div_cancel₀ _ (by positivity)]

theorem cost_le (hν : IsFreeBoundaryState β ν) (hs : Separated ν M R D E) :
    (∑ x ∈ D, ∑ y ∈ E, cost ν R x y) ≤ 2 * variance ν R ^ 2 * gap ν R := by
  rw [← sum_cost hν]
  have hh (x : Site) := Finset.sum_le_sum_of_subset_of_nonneg hs.right
    (f := cost ν R x) fun _ _ _ => cost_nonneg hν _ _ _
  exact (Finset.sum_le_sum fun x (_ : x ∈ D) => hh x).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs.left fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => cost_nonneg hν _ _ _)

theorem summed (hν : IsFreeBoundaryState β ν) (hs : Separated ν M R D E)
    {A : ℝ} (hA : 0 < A)
    (hleg : ∀ x ∈ D, ∀ y ∈ E, leg ν R y x ≤ A * boxSum ν R * scale ν R) :
    (D.card : ℝ) * (E.card * (mass ν R / (box R).card * (boxSum ν R)^2 / 128)) ≤
    M * (mass ν R / (box R).card) * (2 * variance ν R ^ 2 * gap ν R) +
    M * (boxSum ν R / (box R).card) * variance ν R *
      (4 * (mass ν R / (box R).card) * D.card * E.card * |productCov ν R D E|) +
    A * boxSum ν R * variance ν R * (box R).card * (mass ν R / (box R).card) *
      Real.sqrt (overlap ν R / mass ν R) := by
  have h := Finset.sum_le_sum (s := D) fun x hx =>
    Finset.sum_le_sum (s := E) fun y hy => separated_point hν hs hx hy
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h
  simp only [← Finset.mul_sum] at h
  rw [sum_mixed_sub hν hs] at h
  have hX := Threshold.boxSum_pos hν R
  have hY := mass_pos hν R
  have hv := variance_pos hν R
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (cost_le hν hs) (by positivity))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) (by positivity)))
    (product_sum_le hν hs hA hleg))

/-- Remove volume factors after averaging. The lower bound keeps the
actual two box cardinalities until their volume ratios are used. -/
theorem normalize {n d e m a b X Y V g z w : ℝ}
    (hn : 0 < n) (hd : 0 < d) (he : 0 < e) (hm : 0 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hX : 0 < X) (hY : 0 < Y) (hV : 0 < V)
    (hg : 0 ≤ g) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hD : n ≤ m*d) (hE : n ≤ m*e) (hv : V ≤ b*n*X)
    (h : d*(e*(Y*X^2/128)) ≤
      m*Y*(2*V^2*g) + m*(X/n)*V*(4*Y*d*e*w) + a*X*V*n*Y*z) :
    1/128 ≤ 2*m^3*b^2*g + 4*m*b*w + a*b*m^2*z := by
  have hvol : n^2 ≤ m^2*d*e := (sq n).le.trans
    ((mul_le_mul hD hE hn.le (by positivity)).trans_eq (by ring))
  have h1 : V^2 ≤ b^2 * (m^2*d*e) * X^2 := by
    refine (pow_le_pow_left₀ hV.le hv 2).trans ?_
    rw [mul_pow,mul_pow]
    gcongr
  have h2 : m*(X/n)*V*(4*Y*d*e*w) ≤ m*(X/n)*(b*n*X)*(4*Y*d*e*w) := by gcongr
  have h3 : V*n ≤ b*X*(m^2*d*e) := by
    refine (mul_le_mul_of_nonneg_right hv hn.le).trans ?_
    calc
      _ = b*X*n^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvol (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < d*e*Y*X^2 by positivity)
  calc
    _ = d*(e*(Y*X^2/128)) := by ring
    _ ≤ _ := h
    _ ≤ m*Y*(2*(b^2 * (m^2*d*e) * X^2)*g) +
        m*(X/n)*(b*n*X)*(4*Y*d*e*w) + a*X*(b*X*(m^2*d*e))*Y*z := by
      rw [mul_assoc (a*X) V n]
      refine add_le_add (add_le_add ?_ h2) ?_ <;> gcongr
    _ = _ := by field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower
end
