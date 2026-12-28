module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation

/-! A single unit annulus tests singularity at all positive radii.
Only the vacuum has to be scale invariant. A law given near the
unit annulus can itself be transported to the other radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus

open Critical Critical.Interaction QFTInfra.Foundation MeasureTheory
open scoped Topology

variable {Q M : FieldLaw 2} {t Δ : ℝ}

def outward (r : Spacing) (Δ : ℝ) (g : Annulus 1) : Annulus r.val :=
  ⟨r.val ^ (Δ - 3) • Scaling.Dilation.pull ⟨r.val⁻¹,inv_pos.mpr r.property⟩ g.val, by
    intro x hx
    have hg : g.val (r.val⁻¹ • x) ≠ 0 := by
      intro he
      apply hx
      change r.val ^ (Δ - 3) • g.val (r.val⁻¹ • x) = 0
      rw [he,smul_zero]
    have hp := g.property _ hg
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r.property),← div_eq_inv_mul,
      le_div_iff₀ r.property,div_le_iff₀ r.property] at hp
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩⟩

def inward (r : Spacing) (Δ : ℝ) (g : Annulus r.val) : Annulus 1 :=
  ⟨(r.val ^ (Δ - 3))⁻¹ • Scaling.Dilation.pull r g.val, by
    intro x hx
    have hg : g.val (r.val • x) ≠ 0 := by
      intro he
      apply hx
      change (r.val ^ (Δ - 3))⁻¹ • g.val (r.val • x) = 0
      rw [he,smul_zero]
    have hp := g.property _ hg
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.property] at hp
    exact ⟨le_of_mul_le_mul_left (by linarith [hp.1]) r.property,
      le_of_mul_le_mul_left (by linarith [hp.2]) r.property⟩⟩

theorem inward_outward (r : Spacing) (Δ : ℝ) (g : Annulus 1) :
    inward r Δ (outward r Δ g) = g := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  change (r.val ^ (Δ-3))⁻¹ • (r.val ^ (Δ-3) • g.val (r.val⁻¹ • r.val • x)) = g.val x
  rw [inv_smul_smul₀ r.property.ne',inv_smul_smul₀ (Real.rpow_pos_of_pos r.property _).ne']

theorem outward_inward (r : Spacing) (Δ : ℝ) (g : Annulus r.val) :
    outward r Δ (inward r Δ g) = g := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  change r.val ^ (Δ-3) • ((r.val ^ (Δ-3))⁻¹ • g.val (r.val • r.val⁻¹ • x)) = g.val x
  rw [smul_inv_smul₀ r.property.ne',smul_inv_smul₀ (Real.rpow_pos_of_pos r.property _).ne']

def rescale (r : Spacing) (Δ : ℝ) (ω : Field 2) : Field 2 :=
  (r.val ^ (Δ-3))⁻¹ • ω.comp (Scaling.Dilation.pull r)

theorem rescale_measurable (r : Spacing) (Δ : ℝ) : Measurable (rescale r Δ) :=
  (continuous_const_smul _).measurable.comp ((Scaling.Dilation.pull r).precomp ℝ).continuous.measurable

theorem rescale_apply (r : Spacing) (Δ : ℝ) (ω : Field 2) (g : Annulus r.val) :
    rescale r Δ ω g.val = ω (inward r Δ g).val := by
  change (r.val ^ (Δ-3))⁻¹ * ω (Scaling.Dilation.pull r g.val) =
    ω ((r.val ^ (Δ-3))⁻¹ • Scaling.Dilation.pull r g.val)
  rw [map_smul,smul_eq_mul]

theorem rescale_law (h : Scales Q Δ) (r : Spacing) : Q.map (rescale r Δ) = Q := by
  let c := r.val ^ (Δ-3)
  have hc : 0 < c := Real.rpow_pos_of_pos r.property _
  have hp : Continuous (fun ω : Field 2 => ω.comp (Scaling.Dilation.pull r)) := ((Scaling.Dilation.pull r).precomp ℝ).continuous
  have he : Q.map (fun ω => ω.comp (Scaling.Dilation.pull r)) = Q.map (fun ω => c • ω) := h r
  have h' := congrArg (fun P : FieldLaw 2 =>
    (P.map fun ω => c⁻¹ • ω).toMeasure) he
  simp only [ProbabilityMeasure.toMeasure_map] at h'
  rw [Measure.map_map (continuous_const_smul _).measurable hp.measurable,
    Measure.map_map (continuous_const_smul _).measurable
      (continuous_const_smul _).measurable] at h'
  have hi : (fun ω : Field 2 => c⁻¹ • ω) ∘ (fun ω => c • ω) = id :=
    funext fun _ => inv_smul_smul₀ hc.ne' _
  rw [hi,Measure.map_id] at h'
  exact ProbabilityMeasure.toMeasure_injective h'

def back (r : Spacing) (Δ : ℝ) (z : Annulus r.val → ℝ) (g : Annulus 1) :=
  z (outward r Δ g)

theorem back_measurable (r : Spacing) (Δ : ℝ) : Measurable (back r Δ) :=
  Measurable.of_eval fun g => measurable_pi_apply (outward r Δ g)

theorem back_map (Q : FieldLaw 2) (r : Spacing) (Δ : ℝ) :
    ((Q.map (rescale r Δ)).toMeasure.map (read r.val)).map (back r Δ) =
      Q.toMeasure.map (read 1) := by
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (read_measurable _)
    (rescale_measurable ..),Measure.map_map (back_measurable ..)
    ((read_measurable _).comp (rescale_measurable ..))]
  refine congrArg (fun F : Field 2 → Annulus 1 → ℝ => Q.toMeasure.map F) ?_
  funext ω g
  change rescale r Δ ω (outward r Δ g).val = ω g.val
  rw [rescale_apply,inward_outward]

theorem rescale_singular (h : Scales Q Δ) (r : Spacing)
    (hs : (Q.toMeasure.map (read 1)).MutuallySingular (M.toMeasure.map (read 1))) :
    (Q.toMeasure.map (read r.val)).MutuallySingular
      ((M.map (rescale r Δ)).toMeasure.map (read r.val)) := by
  rw [← back_map Q r Δ, ← back_map M r Δ, rescale_law h] at hs
  refine ⟨back r Δ ⁻¹' hs.nullSet,(back_measurable ..) hs.measurableSet_nullSet,?_,?_⟩
  · rw [← Measure.map_apply (back_measurable ..) hs.measurableSet_nullSet]
    exact hs.measure_nullSet
  · rw [← Set.preimage_compl,← Measure.map_apply (back_measurable ..)
      hs.measurableSet_nullSet.compl]
    exact hs.measure_compl_nullSet

theorem all_singular (h : Scales Q Δ) (hM : Scales M Δ) (ht : 0 < t)
    (hs : (Q.toMeasure.map (read 1)).MutuallySingular (M.toMeasure.map (read 1))) :
    (Q.toMeasure.map (read t)).MutuallySingular (M.toMeasure.map (read t)) := by
  have he := rescale_singular h ⟨t,ht⟩ hs
  rw [rescale_law hM] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus
