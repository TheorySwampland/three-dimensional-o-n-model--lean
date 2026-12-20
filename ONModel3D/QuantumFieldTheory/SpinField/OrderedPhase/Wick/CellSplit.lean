module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Cell

/-! A split moment retains the fifth power of the cell radius. If
the two varying slots lie on opposite sides of the split, the estimate
pairs each with the fixed product in its own block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open MeasureTheory QFTInfra.Foundation
open Function (update update_self update_of_ne update_comm)

variable {N : ℕ+} {n : ℕ} {μ : FieldLaw N} {i j : Fin n} {s : Finset (Fin n)}

private theorem blockMoment_update_away (hi : i ∉ s) (μ : FieldLaw N)
    (f : Fin n → SpinTest N) (u : SpinTest N) :
    blockMoment μ s (update f i u) = blockMoment μ s f :=
  blockMoment_congr μ s fun k hk => update_of_ne (show k ≠ i from fun h => hi (h ▸ hk)) u f

private theorem blockMoment_update_one (hi : i ∈ s) (μ : FieldLaw N)
    (f : Fin n → SpinTest N) (u : SpinTest N) :
    blockMoment μ s (update f i u) =
      ∫ ω, ω u * (∏ k ∈ s.erase i, ω (f k)) ∂μ.toMeasure := by
  apply integral_congr_ae
  filter_upwards with ω
  rw [← Finset.mul_prod_erase _ _ hi, update_self]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => ?_)
  rw [update_of_ne (Finset.mem_erase.mp hk).1]

private theorem absorb_fixed_factors {D r M L B C : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    D * r^5 * M * L * B * C ≤ (D * B * C + 1) * r^5 * M * L := by
  rw [add_mul, add_mul, add_mul]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

private theorem Realized.cellBound_same (h : Realized μ) (hij : i ≠ j)
    (hi : i ∈ s) (hj : j ∈ s) : CellBound (h.data.splitMoment s) i j := by
  intro f
  let H (ω : Field N) := ∏ k ∈ (s.erase i).erase j, ω (f k)
  have hh := h.data.integrable_finset_sq ((s.erase i).erase j) f
  obtain ⟨_,_,_,he,hβ,_,hR,hl⟩ := h
  obtain ⟨D,hD,hd⟩ := exists_local_pair_bound he hβ hR hl
  let B := Real.sqrt (∫ ω, (H ω)^2 ∂μ.toMeasure)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨D * B * |blockMoment μ sᶜ f| + 1, by positivity,
    fun x r M L hr hM hL u v hu hv hsu hsv => ?_⟩
  rw [MomentData.splitMoment_apply, blockMoment_update_pair hi hj hij,
    blockMoment_update_away (show j ∉ sᶜ by simpa using hj),
    blockMoment_update_away (show i ∉ sᶜ by simpa using hi), abs_mul]
  exact (mul_le_mul_of_nonneg_right (hd H hh x r M L hr hM hL u v hu hv hsu hsv)
    (abs_nonneg _)).trans (absorb_fixed_factors hr hM hL)

private theorem Realized.cellBound_apart (h : Realized μ) (hij : i ≠ j)
    (hi : i ∈ s) (hj : j ∉ s) : CellBound (h.data.splitMoment s) i j := by
  intro f
  let H₁ (ω : Field N) := ∏ k ∈ s.erase i, ω (f k)
  let H₂ (ω : Field N) := ∏ k ∈ sᶜ.erase j, ω (f k)
  have h₁ := h.data.integrable_finset_sq (s.erase i) f
  have h₂ := h.data.integrable_finset_sq (sᶜ.erase j) f
  obtain ⟨_,_,_,he,hβ,_,hR,hl⟩ := h
  obtain ⟨D,hD,hd⟩ := exists_local_double_bound he hβ hR hl
  let B := Real.sqrt (∫ ω, (H₁ ω)^2 ∂μ.toMeasure)
  let C := Real.sqrt (∫ ω, (H₂ ω)^2 ∂μ.toMeasure)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨D * B * C + 1, by positivity, fun x r M L hr hM hL u v hu hv hsu hsv => ?_⟩
  rw [MomentData.splitMoment_apply, blockMoment_update_away hj, blockMoment_update_one hi,
    update_comm hij, blockMoment_update_away (show i ∉ sᶜ by simpa using hi),
    blockMoment_update_one (Finset.mem_compl.mpr hj)]
  exact (hd H₁ H₂ h₁ h₂ x r M L hr hM hL u v hu hv hsu hsv).trans
    (absorb_fixed_factors hr hM hL)

theorem Realized.cellBound_splitMoment (h : Realized μ) (hij : i ≠ j) (s : Finset (Fin n)) :
    CellBound (h.data.splitMoment s) i j := by
  have hm (t : Finset (Fin n)) (hi : i ∈ t) : CellBound (h.data.splitMoment t) i j := by
    by_cases hj : j ∈ t
    · exact h.cellBound_same hij hi hj
    · exact h.cellBound_apart hij hi hj
  by_cases hi : i ∈ s
  · exact hm s hi
  · rw [← h.data.splitMoment_compl s]
    exact hm sᶜ (Finset.mem_compl.mpr hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
