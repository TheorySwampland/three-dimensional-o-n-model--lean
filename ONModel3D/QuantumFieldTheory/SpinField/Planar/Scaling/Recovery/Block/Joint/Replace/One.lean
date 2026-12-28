module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Replace.Version

/-! The loss of one replacement is controlled by a prediction error for
the product of the other observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace

open MeasureTheory Filter

variable {Ω : Type} {A U : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    {η : ℝ}

theorem one (ha : A ≤ m) (hu : U ≤ A)
    (hf : Measurable[A] f) (hF : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hg : Measurable g) (hG : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (he : 0 < η)
    (h : (∫ x, ((μ[g | A]) x - (μ[g | U]) x)^2 ∂μ) < η^2) :
    |(∫ x, g x * f x ∂μ) - ∫ x, g x * version μ U f x ∂μ| ≤ η := by
  let d (x : Ω) := version μ A g x - version μ U g x
  have hm : Measurable d := (measurable_version.mono ha le_rfl).sub
    (measurable_version.mono (hu.trans ha) le_rfl)
  have hb (x : Ω) : |d x| ≤ 1 :=
    abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (version_mem x).1).trans (version_mem x).2,
        (sub_le_self _ (version_mem x).1).trans (version_mem x).2⟩
  have hi : Integrable d μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))
  have hx : (∫ x, d x ^ 2 ∂μ) < η^2 := by
    refine lt_of_eq_of_lt (integral_congr_ae ?_) h
    filter_upwards [version_ae ha hg hG,version_ae (hu.trans ha) hg hG] with x hx hy
    simp only [d,hx,hy]
  have hs {V : MeasurableSpace Ω} (hv : V ≤ m) :
      letI := m
      Integrable (fun x => version μ V g x * f x) μ :=
    letI := m
    (integrable (measurable_version.mono hv le_rfl) version_mem).mul_bdd
      (hf.mono ha le_rfl).aestronglyMeasurable
      (.of_forall fun x => (Real.norm_of_nonneg (hF x).1).trans_le (hF x).2)
  rw [average ha hg hG hf hF,exchange (hu.trans ha) (hf.mono ha le_rfl) hF hg hG,
    ← integral_sub (hs ha) (hs (hu.trans ha))]
  refine abs_integral_le_integral_abs.trans (le_trans ?_
    (Variation.quadratic hi (.of_forall hb) he hx))
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hi.abs (.of_forall fun x => ?_)
  dsimp only
  rw [← sub_mul,abs_mul,abs_of_nonneg (hF x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF x).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace
