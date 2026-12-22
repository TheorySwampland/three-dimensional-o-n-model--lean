module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Deficit

/-! Quantitative averaging for the two ordinary probe sets. A single common error budget covers their Cartesian product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Bridge Threshold
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {R L : ℕ} {d δ t P : ℝ} {U V : Finset Site}

theorem aggregate (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < R) (ht : 0 < t) (hδ : 0 < δ) (hp : 0 < P)
    (hu : (R:ℝ)^3/4 ≤ U.card) (hv : (R:ℝ)^3/4 ≤ V.card)
    (he : (∑ x ∈ U, ∑ y ∈ V, loss ν (L*R) x y) ≤
      δ*d^2/32 * (R:ℝ)^3 * boxSum ν R ^ 2)
    (hs : ∀ x ∈ U, ∀ y ∈ V,
      t * (δ*d^2 * boxSum ν R * boxDensity ν R) ≤
        4 * (P * boxSum ν R) * fourPoint ν 0 0 x y + t * loss ν (L*R) x y) :
    δ*d^2/(128*P) * (R:ℝ)^3 * boxSum ν R * t ≤
      ∑ x ∈ U, ∑ y ∈ V, fourPoint ν 0 0 x y := by
  have hx := boxSum_pos hν R
  have hg := boxDensity_pos hν hr
  have h := Finset.sum_le_sum fun x hx => Finset.sum_le_sum (hs x hx)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hl : (R:ℝ)^3/4 * ((R:ℝ)^3/4 * (t * (δ*d^2 * boxSum ν R * boxDensity ν R))) ≤
      U.card * (V.card * (t * (δ*d^2 * boxSum ν R * boxDensity ν R))) := by
    gcongr
  have hi := (hl.trans h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he ht.le))
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (P * boxSum ν R) by positivity)
  refine le_trans (le_of_eq ?_) (sub_le_iff_le_add.mpr hi)
  unfold boxDensity
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
