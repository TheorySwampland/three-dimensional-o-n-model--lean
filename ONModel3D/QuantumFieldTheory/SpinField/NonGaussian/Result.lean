module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Final

/-! A non-Gaussian subsequence of the critical free XY spin field in three dimensions. A vanishing fourth cumulant would make the paths of the arrival states follow one potential, against the growth of the box sums. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian

open Critical MeasureTheory QFTInfra.WightmanAxiom

/-- At the free susceptibility threshold, one vanishing mesh gives
a non-Gaussian Euclidean limit, a nonzero Wightman reconstruction with
non-Wick four-point functions and the strict four-test limit in (1). -/
theorem exists_non_gaussian_xy_limit :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2))
      (F : Spacing → SpinConfiguration 2 → Field 2)
      (a : ℕ → Spacing) (μ : FieldLaw 2) (S : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)),
      0 < betaChi ∧ IsFreeBoundaryState betaChi ν ∧ IsNormalized ν F ∧
      StrictAnti a ∧ (∀ j, (a j).val ≤ 1) ∧ IsSpinLimit ν F a μ S W ∧
      HasNonGaussianMarginal μ ∧ HasNonzeroTwoPoint (N := 2) W ∧
      HasNonzeroTruncatedFourPoint W ∧ HasStrictDeficit ν F a μ := by
  refine Long.Cone.Close.exists_limit_of_followed fun ν F hν hF hW => ?_
  obtain ⟨B,hB⟩ := Bridge.Prediction.shrink hν
  refine ⟨max 16 (B*16),fun M hM η hη hη' => ?_⟩
  have hM' : 16 ≤ M := (le_max_left _ _).trans hM
  have hBM : B*16 ≤ M := (le_max_right _ _).trans hM
  obtain ⟨p,C,hp,hp',hC,hb⟩ := Long.Profile.bounds hν hF hW hη hη'
  have hp₀ : 0 ≤ p := by linarith only [hp,hη']
  have hw : ∀ᶠ i : ℕ in Filter.atTop, Long.Profile.Selected ν η i →
      NearLeg.width ν p i ≤ C * Qualification.amplitude ν (2^i) := by
    filter_upwards [hb 0] with i hi hs
    simpa only [Nat.sub_zero,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one] using (hi hs 0 le_rfl).charged
  exact ⟨p,hp₀,hp',Long.Cone.Order.followed hν hη hη' hp₀ hp' hM' hB hBM hC.le hw
    (Long.Cone.Local.supplied_of_calm hν hF hW hη hη' hp₀ hp' hM' hB hBM hC.le hw
      (Long.Cone.Calm.still_free hν hF hW hη)
      (Long.Cone.Calm.ways_state hν hF hW hη hη' hp₀ hp' hC.le hM' hB hBM hw))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian
