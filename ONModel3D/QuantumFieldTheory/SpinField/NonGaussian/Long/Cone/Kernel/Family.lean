module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Field
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The killed kernels of all bounded measurable rates form the field of kernels used for the walk. Uniqueness makes the kernel at a constant rate invariant under every isometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

variable {U : Space → ℝ≥0∞} {w : Space → ℝ≥0∞} {A : Space → Space → ℝ≥0∞} {v V : Space → ℝ≥0}

theorem Green.decreasing (h : Green U) : Walk.Decreasing U :=
  ⟨h.continuous.measurable,fun _ _ hn => h.antitone hn,h.mass_finite,h.scale⟩

/-- Transport of a killed kernel by a measure preserving map that fixes the free kernel. -/
theorem Killed.transport (hA : Killed U w A) (hw : Measurable w) (h : Green U) {σ : Space → Space}
    (hσ : MeasurePreserving σ) (hU : ∀ x y, U (σ x - σ y) = U (x-y)) :
    Killed U (w ∘ σ) fun x y => A (σ x) (σ y) := by
  have hu := h.free_measurable
  have hm := hσ.measurable
  refine ⟨hA.measurable.comp ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd)),
    fun x => hA.diagonal _,fun x y => ?_,fun x y => ?_⟩
  · rw [← hU,← hA.right,comp,comp,← hσ.lintegral_comp (link_measurable hw hA.measurable hu _ _)]
    congr 1
    exact lintegral_congr fun z => congrArg (_ * ·) (hU z y).symm
  · rw [← hU,← hA.left,comp,comp,← hσ.lintegral_comp (link_measurable hw hu hA.measurable _ _)]
    congr 1
    exact lintegral_congr fun z => congrArg (· * _ * _) (hU x z).symm

/-- At a constant rate the kernel only depends on the distance. -/
theorem Killed.radial {c : ℝ≥0∞} (hA : Killed U (fun _ => c) A) (h : Green U) (x y : Space)
    {e : Space} (he : ‖e‖ = 1) : A x y = A 0 (‖y-x‖•e) := by
  have ht : A x y = A 0 (y-x) := by
    have hk := hA.transport measurable_const h (σ := fun z => z+x)
      (measurePreserving_add_right volume x) (fun a b => by rw [add_sub_add_right_eq_sub])
    have hs := congrFun (congrFun (hk.unique h hA measurable_const) 0) (y-x)
    simpa only [zero_add,sub_add_cancel] using hs
  rw [ht]
  have hn : ‖y-x‖ = ‖‖y-x‖•e‖ := by rw [norm_smul,norm_norm,he,mul_one]
  let σ := (ℝ ∙ ((y-x) - ‖y-x‖•e))ᗮ.reflection
  have hk := hA.transport measurable_const h (σ := σ) σ.measurePreserving
    (fun a b => h.radial _ _ (by rw [← map_sub,σ.norm_map]))
  have hs := congrFun (congrFun (hk.unique h hA measurable_const) 0) (y-x)
  rw [map_zero] at hs
  rw [← hs]
  exact congrArg (A 0) (Submodule.reflection_sub hn)

open scoped Classical in
/-- The kernels for all bounded measurable rates. -/
def family (h : Green U) (hP : ∀ v, Test v → Bridged U v) (v : Space → ℝ≥0) :
    Space → Space → ℝ≥0∞ :=
  if hv : Walk.Admissible v then
    (exists_killed h hP hv.1.coe_nnreal_ennreal (ENNReal.coe_ne_top (r := hv.2.choose))
      fun z => ENNReal.coe_le_coe.mpr (hv.2.choose_spec z)).choose
  else 0

variable (h : Green U) (hP : ∀ v, Test v → Bridged U v)

theorem family_spec (hv : Walk.Admissible v) : Killed U (fun z => (v z : ℝ≥0∞)) (family h hP v) ∧
    ∀ x, (∫⁻ z, family h hP v x z * v z) ≤ 1 := by
  rw [family,dite_eq_left hv]
  exact (exists_killed h hP hv.1.coe_nnreal_ennreal (ENNReal.coe_ne_top (r := hv.2.choose))
    fun z => ENNReal.coe_le_coe.mpr (hv.2.choose_spec z)).choose_spec

/-- The field of killed kernels built from the positive bridge times. -/
theorem field : Walk.Field U (family h hP) := by
  refine ⟨h.decreasing,fun v hv => (family_spec h hP hv).1.measurable,fun x => ?_,
    fun v V hv hV hle x => ?_,fun v hv => (family_spec h hP hv).2,fun c hc => ?_⟩
  · have hz := (family_spec h hP (v := 0) (Walk.admissible_const 0)).1
    refine ae_of_all _ fun y => ?_
    rw [h.swap y x,← hz.right x y]
    simp [comp]
  · refine ae_of_all _ fun y => ?_
    refine ((family_spec h hP hv).1.resolvent h (family_spec h hP hV).1
      hv.1.coe_nnreal_ennreal hV.1.coe_nnreal_ennreal
      (fun z => ENNReal.coe_le_coe.mpr (hle z)) x y).trans ?_
    congr 1
  · obtain ⟨e,he⟩ := exists_norm_eq Space (zero_le_one (α := ℝ))
    have hA := (family_spec h hP (Walk.admissible_const c)).1
    refine ⟨fun r => family h hP (fun _ => c) 0 (r•e),?_,fun x => ae_of_all _ fun y => ?_⟩
    · exact (left_section hA.measurable 0).comp (measurable_id.smul_const e)
    · exact hA.radial h x y he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
