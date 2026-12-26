module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Plan
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The likelihood of a Gaussian reading satisfies the lattice inequality jointly
in the exact table and the reading. Ordered readings therefore give posterior
densities satisfying the two-law lattice inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {σ : ℝ}
local notation "E" => (ι → ℝ)

private theorem gaussian_swap {x y z w : ℝ} (hxy : x ≤ y) (hwz : w ≤ z) (σ : ℝ) :
    gaussianPDFReal x (σ ^ 2).toNNReal z * gaussianPDFReal y (σ ^ 2).toNNReal w ≤
      gaussianPDFReal y (σ ^ 2).toNNReal z * gaussianPDFReal x (σ ^ 2).toNNReal w := by
  unfold gaussianPDFReal
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hwz)]

private theorem gaussian_cross (σ x y z w : ℝ) :
    gaussianPDFReal x (σ ^ 2).toNNReal z * gaussianPDFReal y (σ ^ 2).toNNReal w ≤
      gaussianPDFReal (x ⊔ y) (σ ^ 2).toNNReal (z ⊔ w) *
      gaussianPDFReal (x ⊓ y) (σ ^ 2).toNNReal (z ⊓ w) := by
  rcases le_total x y with h|h <;> rcases le_total z w with j|j
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, sup_eq_right.mpr j, inf_eq_left.mpr j, mul_comm]
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, sup_eq_left.mpr j, inf_eq_right.mpr j]
    exact gaussian_swap h j _
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h, sup_eq_right.mpr j, inf_eq_left.mpr j, mul_comm]
    exact gaussian_swap h j _
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h, sup_eq_left.mpr j, inf_eq_right.mpr j]

theorem cross_pdf (σ : ℝ) (x y z w : E) :
    pdf σ x z * pdf σ y w ≤ pdf σ (x ⊔ y) (z ⊔ w) * pdf σ (x ⊓ y) (z ⊓ w) := by
  unfold pdf
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _)) fun _ _ => gaussian_cross _ _ _ _ _

theorem hasDensity_observed (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Ω → E}
    (hW : Measurable W) (hσ : 0 < σ) :
    HasDensity Set.univ (density μ W σ) (observed μ W σ) := by
  refine ⟨(continuous_density μ hW σ).continuousOn, fun z _ => density_pos μ hW hσ z, ?_⟩
  rw [Measure.restrict_univ, observed_density μ hW hσ]

/-- Posterior density on the original box. -/
def postDensity (p : E → ℝ) (μ : Measure E) (σ : ℝ) (z x : E) : ℝ :=
  p x * (pdf σ x z / density μ id σ z)

variable {d : ι → ℝ} {p q : (ι → ℝ) → ℝ} {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem hasDensity_post (hp : HasDensity (Icc 0 d) p μ) (hσ : 0 < σ) (z : E) :
    HasDensity (Icc 0 d) (postDensity p μ σ z) (post μ id σ z) := by
  have hm : Continuous (fun x => pdf σ x z / density μ id σ z) := by
    have h := (continuous_pdf (ι := ι) σ).comp (continuous_id.prodMk (continuous_const (y := z)))
    exact h.div_const _
  have hd := density_pos μ measurable_id hσ z
  refine ⟨hp.continuousOn.mul hm.continuousOn, fun x hx =>
    mul_pos (hp.pos x hx) (div_pos (pdf_pos hσ x z) hd), ?_⟩
  have he := withDensity_mul₀
    (hp.continuousOn.aemeasurable (μ := volume) measurableSet_Icc).ennreal_ofReal
    hm.measurable.ennreal_ofReal.aemeasurable
  unfold post postDensity
  rw [← hp.eq] at he
  simp only [id_eq, ENNReal.ofReal_mul' (div_nonneg (pdf_nonneg _ _ _) hd.le)]
  exact he.symm

theorem cross_post (hp : HasDensity (Icc 0 d) p μ) (hq : HasDensity (Icc 0 d) q ν)
    (h : Cross (Icc 0 d) p q) (hσ : 0 < σ) {z w : E} (hwz : w ≤ z) :
    Cross (Icc 0 d) (postDensity p μ σ z) (postDensity q ν σ w) := by
  intro x hx y hy
  have hxy := mul_pos (hp.pos x hx) (hq.pos y hy)
  have hzw := mul_pos (density_pos μ measurable_id hσ z) (density_pos ν measurable_id hσ w)
  have hf := cross_pdf σ x y z w
  rw [sup_eq_left.mpr hwz, inf_eq_right.mpr hwz] at hf
  unfold postDensity
  conv_lhs => rw [mul_mul_mul_comm, ← mul_div_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm, ← mul_div_mul_comm]
  exact mul_le_mul (h x hx y hy) (div_le_div_of_nonneg_right hf hzw.le)
    (div_nonneg (mul_nonneg (pdf_nonneg _ _ _) (pdf_nonneg _ _ _)) hzw.le)
    (hxy.le.trans (h x hx y hy))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
