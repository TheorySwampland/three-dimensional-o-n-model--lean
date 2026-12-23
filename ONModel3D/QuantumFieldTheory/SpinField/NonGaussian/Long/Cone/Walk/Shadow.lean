module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Decay
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The increments of the walk along a unit direction. Their law is symmetric without atoms and does not depend on the direction. Its line walk bounds the mass which stays below a plane and reads the mass which has crossed one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

variable {U k : Space → ℝ≥0∞} {c : ℝ≥0∞} {S : Set Space} {x e e' : Space} {t L : ℝ}

def height (e y : Space) : ℝ := ⟪e,y⟫

theorem measurable_height (e : Space) : Measurable (height e) := by
  unfold height
  fun_prop

theorem height_add (e y z : Space) : height e (y+z) = height e y + height e z :=
  inner_add_right _ _ _

/-- The law of one increment along `e`. -/
def shadow (k : Space → ℝ≥0∞) (e : Space) : Measure ℝ := (volume.withDensity k).map (height e)

theorem lintegral_shadow (hk : Measurable k) (e : Space) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂shadow k e) = ∫⁻ y, k y * f (height e y) := by
  rw [shadow,lintegral_map hf (measurable_height e)]
  exact lintegral_withDensity_eq_lintegral_mul _ hk (hf.comp (measurable_height e))

theorem Step.shadow_mass (h : Step U k c) (e : Space) : shadow k e univ ≤ 1 := by
  rw [← lintegral_one,lintegral_shadow h.measurable e measurable_const]
  simpa only [mul_one] using h.total

theorem Step.shadow_finite (h : Step U k c) (e : Space) : IsFiniteMeasure (shadow k e) :=
  ⟨(h.shadow_mass e).trans_lt ENNReal.one_lt_top⟩

theorem shadow_null (he : e ≠ 0) : NullSingletonClass (shadow k e) := by
  refine ⟨fun a => ?_⟩
  let f : Space →ₗ[ℝ] ℝ := (innerSL ℝ e).toLinearMap
  have hf : Function.Surjective f := by
    intro b
    refine ⟨(b/⟪e,e⟫) • e,?_⟩
    change ⟪e,(b/⟪e,e⟫) • e⟫ = b
    rw [inner_smul_right,div_mul_cancel₀ _ (inner_self_ne_zero.mpr he)]
  obtain ⟨c,_,hc⟩ := f.exists_map_addHaar_eq_smul_addHaar volume volume hf
  have hz : volume (height e ⁻¹' {a}) = 0 := by
    have hh := congrArg (fun ν : Measure ℝ => ν {a}) hc
    simp only [smul_apply,measure_singleton,smul_zero] at hh
    exact (Measure.map_apply (measurable_height e) (measurableSet_singleton a)).symm.trans hh
  rw [shadow,Measure.map_apply (measurable_height e) (measurableSet_singleton a)]
  exact withDensity_absolutelyContinuous _ _ hz

theorem Step.shadow_symmetric (h : Step U k c) (e : Space) :
    (shadow k e).map (fun a => -a) = shadow k e := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_neg]
  refine (lintegral_shadow h.measurable e (hf.comp measurable_neg)).trans ?_
  rw [lintegral_shadow h.measurable e hf,← lintegral_neg_eq_self]
  refine lintegral_congr fun y => ?_
  rw [h.radial (-y) y (norm_neg y)]
  exact congrArg (fun a => k y * f a) (by simp only [height,inner_neg_right,neg_neg])

theorem Step.shadow_turn (h : Step U k c) (he : ‖e‖ = ‖e'‖) : shadow k e = shadow k e' := by
  let R := (ℝ ∙ (e-e'))ᗮ.reflection
  have hR : R e = e' := Submodule.reflection_sub he
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_shadow h.measurable e hf,lintegral_shadow h.measurable e' hf]
  refine Eq.trans (lintegral_congr fun y => ?_) (R.measurePreserving.lintegral_comp
    (h.measurable.mul (hf.comp (measurable_height e'))))
  change _ = k (R y) * f (height e' (R y))
  rw [h.radial (R y) y (R.norm_map y)]
  exact congrArg (fun a => k y * f a) (by simp only [height,← hR,R.inner_map_map])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
