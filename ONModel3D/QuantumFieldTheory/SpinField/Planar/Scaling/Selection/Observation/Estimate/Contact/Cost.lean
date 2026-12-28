module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Slice

/-! The contact part of the pair and the contact part of its centered
displacement cost the same susceptibility ratio. The estimate does
not require any pointwise regularity of the two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing} {m : ℕ}
    (p : RealTest)

private theorem cut_finite (hm : 0 < m) (G : Site → ℝ) :
    Summable (fun d => cut m d * G d) :=
  summable_of_ne_finset_zero (s := box (2 * m)) fun d hd => by rw [cut_zero hm hd, zero_mul]

theorem mass_row (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m) (a : Spacing) (x : Site) :
    |∑' d, cut m d * sample a p x d * pair ν d| ≤
      SchwartzMap.seminorm ℝ 0 0 p * boxSum ν (2 * m + 1) := by
  have hz (d : Site) (hd : d ∉ box (2 * m + 1)) : d ∉ box (2 * m) :=
    fun h => hd (mem_box_norm.mpr ((mem_box_norm.mp h).trans
      (Nat.cast_le.mpr (Nat.le_succ _))))
  rw [tsum_eq_sum (s := box (2 * m + 1)) (fun d hd => by
    rw [cut_zero hm (hz d hd), zero_mul, zero_mul]), boxSum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (cut_nonneg m d), abs_of_nonneg (pair_nonneg hν d)]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (cut_le m d)).trans
    (sample_abs p a x d)) (pair_le hν d) (pair_nonneg hν d) (apply_nonneg _ _)

theorem velocity_row (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m) (ha : a.val * m ≤ 1)
    {L : ℝ} (hL : 0 < L) (hl : ∀ u v, ‖p u - p v‖ ≤ L * ‖u - v‖) (x : Site) :
    |∑' d, cut m d * sample a p x d * ∑ i, derivative ν i d| ≤
      3 * (4 * SchwartzMap.seminorm ℝ 0 0 p + 2 * L) * boxSum ν (2 * m + 1) := by
  have hs (i : Fin 3) : Summable (fun d => cut m d * sample a p x d * derivative ν i d) := by
    simpa only [mul_assoc] using cut_finite hm (fun d => sample a p x d * derivative ν i d)
  have h := hasSum_sum (s := Finset.univ) fun i _ => (hs i).hasSum
  simp only [Finset.mul_sum, h.tsum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    row_bound p hν hm ha hL hl x i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

theorem bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (a : Spacing), 0 < m → a.val * m ≤ 1 →
      let g := boxSum ν (2 * m + 1) / boxSum ν (meshRadius a)
      |portion ν a p m (spinMoment ν (fun _ => 0))| ≤ C * g ∧
      |portion ν a p m (velocity ν (fun _ => 0))| ≤ C * g := by
  obtain ⟨L, hL, hl⟩ := OrderedPhase.Wick.exists_test_lipschitz_bound p
  let S := SchwartzMap.seminorm ℝ 0 0 p
  have hs : 0 ≤ S := apply_nonneg _ _
  let D := 3 * (4 * S + 2 * L)
  have hd : S ≤ D := by unfold D; linarith
  have hd' := hs.trans hd
  refine ⟨size p * D, mul_nonneg (size_nonneg p) hd', fun m a hm ha => ?_⟩
  constructor
  · apply portion_bound p hν a _ (pair ν) (summable_term (fun _ => 0) (fun _ => p) ν a)
      (moment_pair hν) hd'
    exact fun x => (mass_row p hν hm a x).trans
      (mul_le_mul_of_nonneg_right hd (Threshold.boxSum_pos hν _).le)
  · exact portion_bound p hν a _ (fun d => ∑ i, derivative ν i d)
      (hasSum_velocity (fun _ => 0) (fun _ => p) a hν).summable
      (velocity_pair hν) hd' (velocity_row p hν hm ha hL hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
end
