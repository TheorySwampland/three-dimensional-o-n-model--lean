module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.EasyPlane

/-! Restrict the longitudinal coordinate to an arbitrarily short
interval about the equator. No normalization is needed for a pair of
strict signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Filter MeasureTheory Set QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

def middle : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

def slabWeight (δ : ℝ) : ℝ → ℝ := (Metric.ball middle.val δ).indicator (fun _ => 1)

theorem slab_valid {δ : ℝ} (hδ : 0 < δ) : LineWeight (slabWeight δ) := by
  have he : positivePart (slabWeight δ) = Icc (0 : ℝ) 1 ∩ Metric.ball middle.val δ := by
    ext x
    by_cases h : x ∈ Metric.ball middle.val δ <;> simp [positivePart,slabWeight,h]
  refine ⟨?_,measurable_const.indicator measurableSet_ball,⟨1,?_⟩,?_,?_⟩
  · intro x _
    by_cases h : x ∈ Metric.ball middle.val δ <;> simp [slabWeight,h]
  · intro x _
    by_cases h : x ∈ Metric.ball middle.val δ <;> simp [slabWeight,h]
  · rw [he]
    refine ⟨middle.val,mem_interior_iff_mem_nhds.mpr
      (inter_mem (Icc_mem_nhds ?_ ?_) (Metric.ball_mem_nhds _ hδ))⟩ <;> norm_num [middle]
  · rw [he]
    apply (concaveOn_const (0 : ℝ) ((convex_Icc _ _).inter (convex_ball _ _))).congr
    intro x hx
    simp [slabWeight,hx.2]

def slab {δ : ℝ} (hδ : 0 < δ) : Profile := ⟨slabWeight δ,slab_valid hδ⟩

theorem ae_slab {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ u ∂lineLaw (slab hδ), dist u middle < δ := by
  have hm : Measurable (fun u : unitInterval => ENNReal.ofReal ((slab hδ).val u.val)) :=
    ((slab hδ).property.measurable.comp measurable_subtypeVal).ennreal_ofReal
  rw [lineLaw,ae_withDensity_iff hm]
  apply Eventually.of_forall
  intro u hu
  by_contra h
  have h' : u.val ∉ Metric.ball middle.val δ := h
  simp [slab,slabWeight,h'] at hu

theorem integral_pos_of_full {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hm : μ ≠ 0) (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hf]
  have he : Function.support f =ᵐ[μ] univ :=
    hp.mono fun _ h => ⟨fun _ => trivial,fun _ => h.ne'⟩
  rw [measure_congr he,Measure.measure_univ_pos]
  exact hm

variable {V : Type} [Fintype V]

abbrev heightLaw (w : V → Profile) := Measure.pi fun v => lineLaw (w v)

theorem heightLaw_ne_zero (w : V → Profile) : heightLaw w ≠ 0 := by
  apply Measure.measure_univ_ne_zero.mp
  rw [heightLaw,Measure.pi_univ]
  exact Finset.prod_ne_zero_iff.mpr fun v _ => Measure.measure_univ_ne_zero.mpr (NeZero.ne _)

theorem ae_slab_product (V : Type) [Fintype V] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ u ∂heightLaw (fun _ : V => slab hδ), u ∈ Metric.ball (fun _ => middle) δ := by
  simp only [Metric.mem_ball,dist_pi_lt_iff hδ]
  exact ae_all_iff.mpr fun v =>
    (Measure.quasiMeasurePreserving_eval (fun _ => lineLaw (slab hδ)) v).ae (ae_slab hδ)

def angles (F : (V → Rotor) → ℝ) (u : V → unitInterval) : ℝ :=
  ∫ z, F (fun v => (u v,z v)) ∂XY.product V

theorem continuous_angles {F : (V → Rotor) → ℝ} (hF : Continuous F) :
    Continuous (angles F) := by
  have h : Continuous (fun p : (V → unitInterval) × (V → Circle) =>
      F (fun v => (p.1 v,p.2 v))) := hF.comp (by fun_prop)
  unfold angles
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := XY.product V)
      (f := fun (u : V → unitInterval) z => F (fun v => (u v,z v))) h isCompact_univ

theorem integral_angles (w : V → Profile) {F : (V → Rotor) → ℝ} (hF : Continuous F) :
    (∫ ω, F ω ∂productLaw w) = ∫ u, angles F u ∂heightLaw w := by
  have hp := (measurePreserving_arrowProdEquivProdArrow _ _ V
    (fun v => lineLaw (w v)) (fun _ => XY.uniform)).symm _
  refine (hp.integral_comp' F).symm.trans ?_
  have hc : Continuous (fun p : (V → unitInterval) × (V → Circle) =>
      F (fun v => (p.1 v,p.2 v))) := hF.comp (by fun_prop)
  exact integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem strict_slab {F G : (V → Rotor) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hf : 0 < angles F (fun _ => middle)) (hg : 0 < angles G (fun _ => middle)) :
    ∃ w : V → Profile, 0 < (∫ ω, F ω ∂productLaw w) ∧ 0 < (∫ ω, G ω ∂productLaw w) := by
  have hp := ((continuous_angles hF).continuousAt.eventually (lt_mem_nhds hf)).and
    ((continuous_angles hG).continuousAt.eventually (lt_mem_nhds hg))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hp
  let w : V → Profile := fun _ => slab hδ
  have ha : ∀ᵐ u ∂heightLaw w, 0 < angles F u ∧ 0 < angles G u :=
    (ae_slab_product V hδ).mono fun _ hu => hsub hu
  refine ⟨w,?_⟩
  rw [integral_angles w hF,integral_angles w hG]
  exact ⟨integral_pos_of_full (heightLaw_ne_zero w)
    ((continuous_angles hF).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ha.mono fun _ h => h.1),integral_pos_of_full (heightLaw_ne_zero w)
    ((continuous_angles hG).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ha.mono fun _ h => h.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
