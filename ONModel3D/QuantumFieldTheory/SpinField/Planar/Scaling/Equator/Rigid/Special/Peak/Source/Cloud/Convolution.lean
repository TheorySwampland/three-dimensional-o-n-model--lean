module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Field
public import Mathlib.MeasureTheory.Group.Prod

/-! The actual smeared lattice field equals the integral of
a bare lattice spin against the convolved source. The change
of variables preserves the product measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Critical Stress.Fixed
open Equator.Quiet.Profile (amp amp_pos)
open Equator.Quiet.Profile.Insertion (Frame CompactSource kernel)
open Source.Insertion (kernel_integrable kernel_measurable)
open Source.Lattice (siteAt)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {F : Frame} {f : Point 2 → ℝ} {δ R M : ℝ} {m n : ℕ} {y : Config 2 m}

theorem Holes.compact (h : Holes δ R M y f) : CompactSource f := by
  have hs : Function.support f ⊆ Metric.closedBall 0 R := fun x hx => h.support x hx
  refine ⟨(integrableOn_iff_integrable_of_support_subset hs).mp ?_,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hs⟩
  exact (integrable_const (μ := box R) M).mono' h.measurable.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (h.bound x))

theorem field_continuous (hρ : 0 < F.ρ) (hf : CompactSource f) : Continuous (F.field f) := by
  obtain ⟨S, hs⟩ := F.covers_compact hf.compact
  rw [show F.field f = fun σ => ∑ z ∈ S, F.site f z * (σ z).val 0 from
    funext (hs.field_eq hρ hf.integrable)]
  fun_prop

def valueAt (F : Frame) (x : Point 2) (σ : SpinConfiguration 2) :=
  (σ (siteAt F x)).val 0 / amp F.ν F.t

theorem valueAt_eq (F : Frame) (x : Point 2) (σ : SpinConfiguration 2) :
    Mixed.magnetic F.ν F.t 0 (moveSpin (siteAt F x) σ) = valueAt F x σ := by
  simp [Mixed.magnetic, Selection.Observation.Estimate.Single.spin, valueAt, moveSpin,
    div_eq_inv_mul]
  exact Or.inl rfl

theorem valueAt_measurable (F : Frame) : Measurable (Function.uncurry (valueAt F)) := by
  have hm : Measurable (fun a : SpinConfiguration 2 × Site => (a.1 a.2).val 0) :=
    measurable_from_prod_countable_left fun i => (coordinate_bounded i 0).1
  exact (hm.comp (measurable_snd.prodMk ((Lattice.site_measurable F).comp
    measurable_fst))).div_const _

theorem valueAt_bound (F : Frame) (x : Point 2) (σ : SpinConfiguration 2) :
    ‖valueAt F x σ‖ ≤ (amp F.ν F.t)⁻¹ := by
  have he : ‖(σ (siteAt F x)).val 0‖ ≤ 1 :=
    (PiLp.norm_apply_le _ 0).trans_eq (norm_eq_of_mem_sphere _)
  rw [valueAt, norm_div, Real.norm_of_nonneg (amp_pos _ _).le]
  exact (div_le_div_of_nonneg_right he (amp_pos _ _).le).trans_eq (one_div _)

theorem convolve (hρ : 0 < F.ρ) (hf : Integrable f) (σ : SpinConfiguration 2) :
    F.field f σ = ∫ x, spread F.ρ f x * valueAt F x σ := by
  let g (p : Point 2 × Point 2) :=
    f p.1 * (kernel F.ρ p.2 * valueAt F (p.1 - p.2) σ)
  have hm : Measurable (fun x => valueAt F x σ) :=
    Measurable.of_uncurry_right (f := valueAt F) (y := σ) (valueAt_measurable F)
  have hi : Integrable g (volume.prod volume) := by
    have hu := (hf.norm.mul_prod (kernel_integrable hρ).norm).mul_const (amp F.ν F.t)⁻¹
    refine hu.mono' (hf.aestronglyMeasurable.comp_fst.mul
      (((kernel_measurable _).comp measurable_snd).mul
        (hm.comp measurable_sub)).aestronglyMeasurable) ?_
    filter_upwards with p
    unfold g
    simp only [norm_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (valueAt_bound F _ σ) (mul_nonneg (norm_nonneg _)
      (norm_nonneg _))
  let sh (p : Point 2 × Point 2) := (p.1 + p.2, p.2)
  have hp : MeasurePreserving sh (volume.prod volume) (volume.prod volume) :=
    measurePreserving_add_prod _ _
  have hc := hp.integrable_comp_of_integrable hi
  calc
    _ = ∫ p, g p ∂volume.prod volume := by
      rw [integral_prod _ hi]
      simp only [g, Frame.field, Frame.point, integral_const_mul, valueAt, siteAt]
    _ = ∫ p, (g ∘ sh) p ∂volume.prod volume := by
      have ha : AEStronglyMeasurable g ((volume.prod volume).map sh) := by
        rw [hp.map_eq]
        exact hi.aestronglyMeasurable
      have he := integral_map hp.measurable.aemeasurable ha
      rw [hp.map_eq] at he
      exact he
    _ = _ := by
      rw [integral_prod _ hc]
      simp only [Function.comp_apply, sh, g, add_sub_cancel_right, spread,
        ← integral_mul_const, mul_left_comm (f _) (kernel _ _), mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
