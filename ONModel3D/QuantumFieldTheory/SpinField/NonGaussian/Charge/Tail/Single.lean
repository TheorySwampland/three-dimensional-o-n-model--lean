module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Expansion

/-! The ordinary charge-two row sum already bounds each single average
in L². For a product of two averages the same normalization is applied
separately to each of the two rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {R M : ℕ} {D E : Finset Site}

theorem card_mass_le (hν : IsFreeBoundaryState β ν)
    (hd : (box R).card ≤ M * D.card) :
    (D.card : ℝ) * mass ν R ≤ M * (scale ν R * D.card)^2 := by
  have he : scale ν R ^ 2 * (box R).card = mass ν R := by
    rw [scale_sq hν, div_mul_cancel₀ _ (Nat.cast_pos.mpr (card_box_pos R) : 0 < (_:ℝ)).ne']
  have hv : ((box R).card : ℝ) ≤ M * (D.card : ℝ) := by exact_mod_cast hd
  calc
    _ = (D.card : ℝ) * (scale ν R ^ 2 * (box R).card) := by rw [he]
    _ ≤ (D.card : ℝ) * (scale ν R ^ 2 * (M * (D.card : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem kernel_row_le (hν : IsFreeBoundaryState β ν) {x : Site}
    (hd : ∀ y ∈ D, x - y ∈ box R) :
    ∑ y ∈ D, kernel ν (x - y) ≤ mass ν R := by
  have hinj : Set.InjOn (fun y => x - y) (D : Set Site) :=
    fun _ _ _ _ heq => sub_right_injective heq
  rw [← Finset.sum_image (f := kernel ν) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => kernel_nonneg hν _)
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  exact hd y hy

theorem complexAverage_norm_sq (ν : ProbabilityMeasure (SpinConfiguration 2))
    (R : ℕ) (D : Finset Site) (σ : SpinConfiguration 2) :
    ‖complexAverage ν R D σ‖^2 = ‖harmonicSum D σ‖^2 / (scale ν R * D.card)^2 := by
  rw [complexAverage, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

theorem average_second (hν : IsFreeBoundaryState β ν)
    (hd : (box R).card ≤ M * D.card) (hs : ∀ x ∈ D, ∀ y ∈ D, x - y ∈ box R) :
    (∫ σ, (average ν R D σ)^2 ∂ν.toMeasure) ≤ M := by
  have hpos : 0 < D.card := Nat.pos_of_ne_zero fun h =>
    (card_box_pos R).not_ge (by simpa only [h, mul_zero] using hd)
  have hb := scale_pos hν R
  refine (integral_mono
    (((continuous_average ν R D).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((continuous_complexAverage ν R D).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (average_sq_le ν R D)).trans ?_
  change (∫ σ, ‖complexAverage ν R D σ‖^2 ∂ν.toMeasure) ≤ (M : ℝ)
  simp only [complexAverage_norm_sq, integral_div, integral_harmonicSum_sq hν]
  rw [div_le_iff₀ (by positivity : 0 < (scale ν R * D.card)^2)]
  refine le_trans ?_ (card_mass_le hν hd)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => kernel_row_le hν (hs x hx)

theorem average_second_pair (hν : IsFreeBoundaryState β ν) (h : Separated ν M R D E) :
    (∫ σ, (average ν R D σ)^2 ∂ν.toMeasure) ≤ M ∧
    (∫ σ, (average ν R E σ)^2 ∂ν.toMeasure) ≤ M :=
  ⟨average_second hν h.card_left (fun x hx y hy => (h.diam_left x hx y hy).1),
    average_second hν h.card_right (fun x hx y hy => (h.diam_right x hx y hy).1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail
end
