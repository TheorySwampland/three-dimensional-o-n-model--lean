module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Density

/-! Translation and phase rotation of a planar Gaussian, including
zero variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

theorem preserving_isometry (v : ℝ) (a : ℂ) {f : ℂ → ℂ} (hf : MeasurePreserving f)
    (hi : Isometry f) : MeasurePreserving f (gauss v a) (gauss v (f a)) := by
  rcases le_or_gt v 0 with hv | hv
  · rw [gauss_nonpos hv, gauss_nonpos hv]
    exact ⟨hf.measurable, Measure.map_dirac _⟩
  rw [gauss_eq hv, gauss_eq hv]
  refine preserving_density hf (continuous_pdf_right _ _).measurable.ennreal_ofReal fun z => ?_
  rw [pdf, pdf, ← dist_eq_norm, ← dist_eq_norm, hi.dist_eq]

theorem translate (v : ℝ) (a b : ℂ) :
    MeasurePreserving (fun z => b + z) (gauss v a) (gauss v (b+a)) :=
  preserving_isometry v a (measurePreserving_add_left _ b) (isometry_add_left b)

theorem shift (v : ℝ) (a : ℂ) :
    MeasurePreserving (fun z => a + z) (gauss v 0) (gauss v a) := by
  simpa only [add_zero] using translate v 0 a

theorem rotate (v : ℝ) (a : ℂ) (u : Circle) :
    MeasurePreserving (fun z => (u:ℂ) * z) (gauss v a) (gauss v ((u:ℂ)*a)) :=
  preserving_isometry v a (XY.phaseMul u).measurePreserving (XY.phaseMul u).isometry

theorem rotate_zero (v : ℝ) (u : Circle) :
    MeasurePreserving (fun z => (u:ℂ) * z) (gauss v 0) (gauss v 0) := by
  simpa only [mul_zero] using rotate v 0 u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_shift (v : ℝ) (a : ℂ) (f : ℂ → E) :
    (∫ z, f (a + z) ∂gauss v 0) = ∫ z, f z ∂gauss v a :=
  (shift v a).integral_comp (Homeomorph.addLeft a).measurableEmbedding f

omit [NormedSpace ℝ E] in
theorem integrable_shift (v : ℝ) (a : ℂ) (f : ℂ → E) :
    Integrable (fun z => f (a + z)) (gauss v 0) ↔ Integrable f (gauss v a) :=
  (shift v a).integrable_comp_emb (Homeomorph.addLeft a).measurableEmbedding

theorem integral_rotate (v : ℝ) (u : Circle) (f : ℂ → E) :
    (∫ z, f ((u : ℂ) * z) ∂gauss v 0) = ∫ z, f z ∂gauss v 0 :=
  (rotate_zero v u).integral_comp (XY.phaseMul u).toHomeomorph.measurableEmbedding f

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
