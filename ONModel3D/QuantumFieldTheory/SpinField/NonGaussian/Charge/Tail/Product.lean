module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Single
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Row

/-! Sum the reflected charge estimate on the two distinct cubes.
Neither the distance between two points on the left nor the distance
between two points on the right is replaced by their minimum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {R M : ℕ} {D E : Finset Site}
  {A ε C : ℝ}

/-- The pointwise conclusion of the reflection argument (9), on this
pair of subboxes. The radii are allowed to vanish independently. -/
def Across (ν : ProbabilityMeasure (SpinConfiguration 2)) (D E : Finset Site) (A : ℝ) : Prop :=
  ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ E, ∀ y' ∈ E, ∀ r s : ℕ,
    (r : ℝ) = dist x x' → (s : ℝ) = dist y y' →
      (∫ σ, XY.re ((XY.point (σ x) * XY.point (σ y) /
        (XY.point (σ x') * XY.point (σ y')))^2) ∂ν.toMeasure) ≤
        A * (mass ν r / (box r).card) * (mass ν s / (box s).card)

theorem pair_sum_le (hν : IsFreeBoundaryState β ν) (he : 0 < ε) (hc : 1 ≤ C)
    (h : Regular (mass ν) ε C R) (hd : (box R).card ≤ M * D.card)
    (hs : ∀ x ∈ D, ∀ y ∈ D, x - y ∈ box R) :
    ∑ x ∈ D, ∑ x' ∈ D, envelope ν (x - x') ≤
      rowConstant ε C * M * (scale ν R * D.card)^2 := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun x hx => row_le hν he hc h (hs x hx)).trans ?_
  rw [nsmul_eq_mul, mul_left_comm, mul_assoc (rowConstant ε C)]
  exact mul_le_mul_of_nonneg_left (card_mass_le hν hd) (rowConstant_pos he hc).le

theorem integral_product_le (h : Across ν D E A) :
    (∫ σ, ‖harmonicSum D σ * harmonicSum E σ‖^2 ∂ν.toMeasure) ≤
      A * (∑ x ∈ D, ∑ x' ∈ D, envelope ν (x - x')) *
        (∑ y ∈ E, ∑ y' ∈ E, envelope ν (y - y')) := by
  rw [integral_product_sq, mul_assoc]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun x' hx' =>
    Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun y' hy' => ?_
  exact h x hx x' hx' y hy y' hy' _ _ (radius_sub x x') (radius_sub y y')

theorem complex_product_le (hν : IsFreeBoundaryState β ν) (he : 0 < ε) (hc : 1 ≤ C)
    (h : Regular (mass ν) ε C R) (hd : Separated ν M R D E) (ha : 0 ≤ A)
    (hp : Across ν D E A) :
    (∫ σ, ‖complexAverage ν R D σ * complexAverage ν R E σ‖^2 ∂ν.toMeasure) ≤
      A * (rowConstant ε C * M)^2 := by
  have hb := scale_pos hν R
  have hd₁ := hd.left_pos
  have hd₂ := hd.right_pos
  have hnorm (σ : SpinConfiguration 2) :
      ‖complexAverage ν R D σ * complexAverage ν R E σ‖^2 =
        ‖harmonicSum D σ * harmonicSum E σ‖^2 /
          ((scale ν R * D.card)^2 * (scale ν R * E.card)^2) := by
    rw [norm_mul, mul_pow, complexAverage_norm_sq, complexAverage_norm_sq,
      div_mul_div_comm, norm_mul, mul_pow ‖harmonicSum D σ‖ ‖harmonicSum E σ‖ 2]
  simp only [hnorm, integral_div]
  rw [div_le_iff₀ (by positivity : 0 < (scale ν R * D.card)^2 * (scale ν R * E.card)^2)]
  have hD := pair_sum_le hν he hc h hd.card_left (fun x hx z hz => (hd.diam_left x hx z hz).1)
  have hE := pair_sum_le hν he hc h hd.card_right (fun y hy z hz => (hd.diam_right y hy z hz).1)
  have hr := rowConstant_pos he hc
  refine (integral_product_le hp).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hD ha) hE ?_ (by positivity)).trans_eq ?_
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => envelope_nonneg hν _
  · ring

theorem real_le_complex (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (D E : Finset Site) :
    (∫ σ, (average ν R D σ)^2 * (average ν R E σ)^2 ∂ν.toMeasure) ≤
      ∫ σ, ‖complexAverage ν R D σ * complexAverage ν R E σ‖^2 ∂ν.toMeasure := by
  have hl := ((continuous_average ν R D).pow 2).mul ((continuous_average ν R E).pow 2)
  have hr := ((continuous_complexAverage ν R D).mul (continuous_complexAverage ν R E)).norm.pow 2
  refine integral_mono (hl.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hr.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro σ
  change (average ν R D σ)^2 * (average ν R E σ)^2 ≤
    ‖complexAverage ν R D σ * complexAverage ν R E σ‖^2
  rw [norm_mul, mul_pow]
  exact mul_le_mul (average_sq_le ν R D σ) (average_sq_le ν R E σ) (sq_nonneg _) (sq_nonneg _)

/-- (8) with an explicit constant independent of R, D and E. -/
theorem product_le (hν : IsFreeBoundaryState β ν) (he : 0 < ε) (hc : 1 ≤ C)
    (h : Regular (mass ν) ε C R) (hd : Separated ν M R D E) (ha : 0 ≤ A)
    (hp : Across ν D E A) :
    (∫ σ, (average ν R D σ)^2 * (average ν R E σ)^2 ∂ν.toMeasure) ≤
      A * (rowConstant ε C * M)^2 :=
  (real_le_complex ν R D E).trans (complex_product_le hν he hc h hd ha hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail
end
