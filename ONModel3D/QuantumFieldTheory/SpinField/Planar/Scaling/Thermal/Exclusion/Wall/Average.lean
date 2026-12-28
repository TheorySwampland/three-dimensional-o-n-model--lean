module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Projection

/-! Averaging magnetic preparations with a nonnegative source.
The square cost grows with the square of the normalized position volume,
even when the chosen observable depends on the full list of bonds. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Pair

open MeasureTheory

/-- One approximate reading with bounded weighted second moment. -/
def Prepared (p : Pair) (u D ε : ℝ) : Prop :=
  ∃ U : Observable, (∫ σ, p.X σ * U σ ^ 2 ∂vacuum) ≤ D ∧
    |u - ∫ σ, p.X σ * U σ ∂vacuum| ≤ ε

variable {p : Pair} {u D ε : ℝ}

theorem Prepared.mono (h : p.Prepared u D ε) {η : ℝ} (he : ε ≤ η) :
    p.Prepared u D η := by
  obtain ⟨U, hu, h⟩ := h
  exact ⟨U, hu, h.trans he⟩

theorem prepared_zero (p : Pair) (hD : 0 ≤ D) (hu : |u| ≤ ε) :
    p.Prepared u D ε := by
  refine ⟨0, ?_, ?_⟩ <;> simp [hD, hu]

variable {α : Type*} {S : Finset α} {U : α → Observable} {W V : ℝ}

private theorem average_square (p : Pair) (U : α → Observable)
    (hW : 0 < W) (hV : (S.card : ℝ) ≤ V * W) (hD : 0 ≤ D)
    (h : ∀ i ∈ S, (∫ σ, p.X σ * U i σ ^ 2 ∂vacuum) ≤ D) :
    (∫ σ, p.X σ * ((∑ i ∈ S, U i σ) / W) ^ 2 ∂vacuum) ≤ V ^ 2 * D := by
  have hi (i : α) : Integrable (fun σ => p.X σ * U i σ ^ 2) vacuum :=
    integrable (p.X * U i ^ 2)
  have hj : Integrable (fun σ => p.X σ * (∑ i ∈ S, U i σ) ^ 2) vacuum :=
    (p.X.continuous.mul ((continuous_finsetSum S fun i _ => (U i).continuous).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [div_pow, ← mul_div_assoc, integral_div]
  rw [div_le_iff₀ (by positivity)]
  have hb (σ : SpinConfiguration 2) :
      p.X σ * (∑ i ∈ S, U i σ)^2 ≤
        (S.card : ℝ) * ∑ i ∈ S, p.X σ * U i σ ^ 2 := by
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (p.near_nonneg σ)
  refine (integral_mono hj ((integrable_finsetSum _ fun i _ => hi i).const_mul _) hb).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hV 2) hD).trans_eq
    (by ring)

theorem prepared_average {u η : α → ℝ}
    (hW : 0 < W) (hV : (S.card : ℝ) ≤ V * W) (hD : 0 ≤ D)
    (h : ∀ i ∈ S, p.Prepared (u i) D (η i)) :
    p.Prepared ((∑ i ∈ S, u i) / W) (V ^ 2 * D) ((∑ i ∈ S, η i) / W) := by
  unfold Prepared at h
  choose! U hsq herr using h
  let F : Observable := W⁻¹ • ∑ i ∈ S, U i
  have hf (σ : SpinConfiguration 2) : F σ = (∑ i ∈ S, U i σ) / W := by
    simp only [F, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul, inv_mul_eq_div]
  refine ⟨F, ?_, ?_⟩
  · simp_rw [hf]
    exact average_square p U hW hV hD hsq
  have hi (i : α) : Integrable (fun σ => p.X σ * U i σ) vacuum := integrable (p.X * U i)
  simp_rw [hf, ← mul_div_assoc, integral_div, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hi i, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos hW]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum herr)) hW.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Pair
