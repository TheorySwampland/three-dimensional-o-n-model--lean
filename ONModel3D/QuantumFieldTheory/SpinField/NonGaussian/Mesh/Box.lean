module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.BoxMoment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record

/-! Real box deficits under the diagonal Wick hypothesis. The fixed
Schwartz plateau controls the sharp box at every fine spacing.
The estimate survives division by the actual box variance squared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh

open Critical Filter MeasureTheory
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2}

/-- Restrict the nonnegative series for the plateau deficit to the
ordered tuples lying entirely in the box. The plateau equals one there. -/
theorem boxDeficit_le_plateau (hν : IsFreeBoundaryState β ν) (hF : IsNormalized ν F)
    {a : Spacing} (ha : a.val ≤ 1) {R : ℕ} (hR : meshRadius a = R) :
    boxDeficit ν R / ((R:ℝ)^3 * boxSum ν R)^2 ≤
      -fourthCumulant (ν.map (F a)) (EuclideanSpace.single (0 : Fin 2) 1)
        (fun _ => plateau) := by
  have h := input_of_free hν
  have hg := h.positive.twoPoint_nonneg
  have hp := amplitude_pos hg (meshRadius_pos a)
  have hone (x : ↥(box R)) : sampleCoeff ν a plateau x.val = amplitude ν R := by
    have hmem : x.val ∈ box (2 * meshRadius a) := by
      rw [hR]
      have hz : (0 : Site) ∈ box R := by simp [box,Fintype.mem_piFinset]
      simpa only [add_zero] using add_mem_double_box x.property hz
    rw [sampleCoeff,plateau_sample ha hmem,mul_one,hR]
  have hpow : (amplitude ν R)^4 = (((R:ℝ)^3 * boxSum ν R)^2)⁻¹ := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, amplitude, inv_pow, Real.sq_sqrt
      (mul_nonneg (by positivity) (susceptibility_pos hg _).le), inv_pow, Threshold.boxSum_eq]
  have hc (x : Site) : 0 ≤ sampleCoeff ν a plateau x := mul_nonneg hp.le (plateau_nonneg _)

  have hs := (h.hasSum_cumulant hF ha (fun _ => plateau)).neg
  have hle := hs.summable.sum_le_tsum (Finset.univ.map (tupleEmbedding 4 (box R)))
    (fun x _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Finset.prod_nonneg fun _ _ => hc _)
      (latticeCumulant_nonpos_of_free hν x)))
  rw [hs.tsum_eq,Finset.sum_map] at hle
  refine le_trans ?_ hle
  rw [div_eq_mul_inv,← hpow,mul_comm,boxDeficit_eq_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have he : (∏ i, sampleCoeff ν a plateau (tupleEmbedding 4 (box R) x i)) =
      (amplitude ν R)^4 := by
    change (∏ i, sampleCoeff ν a plateau (x i).val) = _
    simp only [hone,Fin.prod_const]
  rw [he,mul_neg]
  exact le_rfl

/-- All integer radii are obtained at reciprocal lattice spacings.
Only the plateau instance of the vanishing hypothesis is used. -/
theorem boxDeficit_tendsto (hν : IsFreeBoundaryState β ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) :
    Tendsto (fun R : ℕ => boxDeficit ν R / ((R:ℝ)^3 * boxSum ν R)^2) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hv := vanishing_reciprocal (r := Nat.succ) (strictMono_id.add_const 1) Nat.succ_pos
  have hlim := ((hW plateau plateau_nonneg).comp (Ratio.tendsto_atBot_of_vanishing hv)).neg
  rw [neg_zero] at hlim
  refine squeeze_zero (fun _ => div_nonneg (boxDeficit_nonneg hν _) (sq_nonneg _)) ?_ hlim
  intro r
  have ha : (reciprocal (r+1) (Nat.succ_pos r)).val ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos r)
  exact boxDeficit_le_plateau hν hF ha (meshRadius_reciprocal _ (Nat.succ_pos r))

theorem boxRatio_le (hν : IsFreeBoundaryState β ν) {R : ℕ} (hR : 0 < R) :
    boxDeficit ν R / (boxVariance ν R)^2 ≤
      4 * (boxDeficit ν R / ((R:ℝ)^3 * boxSum ν R)^2) := by
  have h := input_of_free hν
  have hp : 0 < boxSum ν R := susceptibility_pos h.positive.twoPoint_nonneg R
  have hv : (R:ℝ)^3 * boxSum ν R / 2 ≤ boxVariance ν R := by
    refine le_trans ?_ (h.boxVariance_lower R)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _) hp.le)
      (by norm_num)
  calc
    _ ≤ boxDeficit ν R / ((R:ℝ)^3 * boxSum ν R / 2)^2 :=
      div_le_div_of_nonneg_left (boxDeficit_nonneg hν R) (by positivity)
        (pow_le_pow_left₀ (by positivity) hv 2)
    _ = _ := by rw [div_pow,div_div_eq_mul_div]; ring

theorem boxRatio_tendsto (hν : IsFreeBoundaryState β ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) :
    Tendsto (fun R : ℕ => boxDeficit ν R / (boxVariance ν R)^2) atTop (𝓝 0) := by
  have hlim := (boxDeficit_tendsto hν hF hW).const_mul 4
  rw [mul_zero] at hlim
  exact squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (boxDeficit_nonneg hν _) (sq_nonneg _))
    ((eventually_gt_atTop 0).mono fun _ hR => boxRatio_le hν hR) hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh
end
