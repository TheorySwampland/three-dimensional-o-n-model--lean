module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primitive.Ray
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! The squared ray norm depends on the two-time inner products.
A product of the fourth-order bounds dominates their double integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {C t : ℝ}

theorem ray_norm_sq_eq_integral {V : ℝ → E} (hV : IntegrableOn V (Ioi t)) :
    ‖ray V t‖^2 =
      9 * ∫ z : ℝ × ℝ, (⟪V z.1, V z.2⟫_ℂ).re ∂(volume.restrict (Ioi t)).prod (volume.restrict (Ioi t)) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hi := integral_prod_bilin (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) hV hV
  change (∫ z : ℝ × ℝ, (⟪V z.1, V z.2⟫_ℂ).re
      ∂(volume.restrict (Ioi t)).prod (volume.restrict (Ioi t))) =
    ⟪∫ r in Ioi t, V r, ∫ r in Ioi t, V r⟫_ℝ at hi
  rw [hi, real_inner_self_eq_norm_sq, ray, norm_smul, mul_pow]
  norm_num

theorem ray_norm_sq_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {V : ι → ℝ → E} {V₀ : ℝ → E} (ht : 0 < t)
    (hc₀ : ContinuousOn V₀ (Ioi 0)) (hb₀ : ∀ r > 0, ‖V₀ r‖ ≤ C * (r^4)⁻¹)
    (he : ∀ᶠ i in l, ContinuousOn (V i) (Ioi 0) ∧ ∀ r > 0, ‖V i r‖ ≤ C * (r^4)⁻¹)
    (hinner : ∀ r u, t < r → t < u →
      Tendsto (fun i => (⟪V i r, V i u⟫_ℂ).re) l (𝓝 ((⟪V₀ r, V₀ u⟫_ℂ).re))) :
    Tendsto (fun i => ‖ray (V i) t‖^2) l (𝓝 (‖ray V₀ t‖^2)) := by
  let μ := volume.restrict (Ioi t)
  let F (i : ι) (z : ℝ × ℝ) := (⟪V i z.1, V i z.2⟫_ℂ).re
  let F₀ (z : ℝ × ℝ) := (⟪V₀ z.1, V₀ z.2⟫_ℂ).re
  let B (r : ℝ) := C * (r^4)⁻¹
  have ht' : ∀ᵐ r ∂μ, t < r := ae_restrict_mem measurableSet_Ioi
  have hp : ∀ᵐ z ∂μ.prod μ, z ∈ Ioi t ×ˢ Ioi t := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    filter_upwards [ht'] with r hr
    exact ht'.mono fun u hu => ⟨hr, hu⟩
  have hc : Continuous (fun p : E × E => (⟪p.1, p.2⟫_ℂ).re) :=
    Complex.continuous_re.comp continuous_inner
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (F i) (μ.prod μ) := he.mono fun i hi =>
    let hv : Integrable (V i) μ := ray_integrable hi.1 hi.2 ht
    hc.comp_aestronglyMeasurable (hv.1.comp_fst.prodMk hv.1.comp_snd)
  have hu : ∀ᶠ i in l, ∀ᵐ z ∂μ.prod μ, ‖F i z‖ ≤ B z.1 * B z.2 := by
    filter_upwards [he] with i hi
    filter_upwards [hp] with z hz
    have h₁ := hi.2 z.1 (ht.trans hz.1)
    have h₂ := hi.2 z.2 (ht.trans hz.2)
    calc
      ‖F i z‖ = |(⟪V i z.1, V i z.2⟫_ℂ).re| := Real.norm_eq_abs _
      _ ≤ ‖⟪V i z.1, V i z.2⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖V i z.1‖ * ‖V i z.2‖ := norm_inner_le_norm _ _
      _ ≤ B z.1 * B z.2 := mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  have hB : Integrable B μ := ray_weight_integrable C ht
  have hlim : ∀ᵐ z ∂μ.prod μ, Tendsto (fun i => F i z) l (𝓝 (F₀ z)) :=
    hp.mono fun z hz => hinner z.1 z.2 hz.1 hz.2
  have H := tendsto_integral_filter_of_dominated_convergence _ hm hu (hB.mul_prod hB) hlim
  rw [ray_norm_sq_eq_integral (ray_integrable hc₀ hb₀ ht)]
  exact (H.const_mul (9:ℝ)).congr'
    (he.mono fun i hi => (ray_norm_sq_eq_integral (ray_integrable hi.1 hi.2 ht)).symm)

theorem ray_norm_sq_continuousAt {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {V : X → ℝ → E} {x : X} (ht : 0 < t)
    (hc : ∀ z, ContinuousOn (V z) (Ioi 0)) (hb : ∀ z r, 0 < r → ‖V z r‖ ≤ C * (r^4)⁻¹)
    (hinner : ∀ r u, t < r → t < u → ContinuousAt (fun z => (⟪V z r, V z u⟫_ℂ).re) x) :
    ContinuousAt (fun z => ‖ray (V z) t‖^2) x :=
  ray_norm_sq_tendsto ht (hc x) (hb x) (.of_forall fun z => ⟨hc z, hb z⟩) hinner

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
