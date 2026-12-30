module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Dilation on the whole magnetic law. The field weight includes the
Jacobian of the test and the zero-plane record is preserved in both
directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory Set QFTInfra.Foundation
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Selection.Letter.Packet.Field.Plane (zeroRecord thickness normal)
open Selection.Letter.Packet.Field.Plane.Projection (strip)
open scoped Topology

variable (Δ : ℝ) {s : ℝ} (hs : 0 < s)

/-- The test at the dilated point. -/
def scaleTest : SpinTest 2 →L[ℝ] SpinTest 2 :=
  s ^ (Δ - 3) • Dilation.pull ⟨s⁻¹,inv_pos.mpr hs⟩

theorem scaleTest_apply (f : SpinTest 2) (x : Point 2) :
    scaleTest Δ hs f x = s ^ (Δ - 3) • f (s⁻¹ • x) := rfl

theorem scaleTest_undo (f : SpinTest 2) :
    scaleTest Δ hs (scaleTest Δ (inv_pos.mpr hs) f) = f := by
  refine SchwartzMap.ext fun x => ?_
  rw [scaleTest_apply,scaleTest_apply,inv_inv,smul_inv_smul₀ hs.ne',Real.inv_rpow hs.le,
    smul_inv_smul₀ (Real.rpow_pos_of_pos hs _).ne']

theorem scaleTest_compact {f : SpinTest 2} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(scaleTest Δ hs f) :=
  (hf.comp_homeomorph (Dilation.space ⟨s⁻¹,inv_pos.mpr hs⟩).toHomeomorph).smul_left
    (f := fun _ => s ^ (Δ-3))

theorem scaleTest_support (f : SpinTest 2) {x : Point 2} (hx : x ∈ tsupport ⇑(scaleTest Δ hs f)) :
    s⁻¹ • x ∈ tsupport ⇑f := by
  let e := (Dilation.space ⟨s⁻¹,inv_pos.mpr hs⟩).toHomeomorph
  change x ∈ e ⁻¹' tsupport ⇑f
  rw [← tsupport_comp_eq_preimage]
  exact tsupport_smul_subset_right (fun _ => s ^ (Δ-3)) (⇑f ∘ e) hx

/-- Composition of the field with the weighted dilation of tests. -/
def scaleField : Field 2 ≃ᵐ Field 2 where
  toFun ω := ω.comp (scaleTest Δ hs)
  invFun ω := ω.comp (scaleTest Δ (inv_pos.mpr hs))
  left_inv ω := ContinuousLinearMap.ext fun f => congrArg ω (scaleTest_undo Δ hs f)
  right_inv ω := by
    refine ContinuousLinearMap.ext fun f => congrArg ω ?_
    refine SchwartzMap.ext fun x => ?_
    change scaleTest Δ (inv_pos.mpr hs) (scaleTest Δ hs f) x = f x
    rw [scaleTest_apply,scaleTest_apply,inv_inv,inv_smul_smul₀ hs.ne',Real.inv_rpow hs.le,
      inv_smul_smul₀ (Real.rpow_pos_of_pos hs _).ne']
  measurable_toFun := ((scaleTest Δ hs).precomp ℝ).continuous.measurable
  measurable_invFun := ((scaleTest Δ (inv_pos.mpr hs)).precomp ℝ).continuous.measurable

theorem scaleField_apply (ω : Field 2) (f : SpinTest 2) :
    scaleField Δ hs ω f = ω (scaleTest Δ hs f) := rfl

theorem scaleField_info (U V : Set (Point 2)) (h : ∀ x, s⁻¹ • x ∈ U → x ∈ V) :
    @Measurable _ _ (info V) (info U) (scaleField Δ hs) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info V
  exact Measurable.of_eval fun f => evaluate (scaleTest_compact Δ hs f.property.1)
    fun x hx => h x (f.property.2 (scaleTest_support Δ hs f.val hx))

theorem scaleField_record :
    @Measurable _ _ zeroRecord zeroRecord (scaleField Δ hs) := by
  intro A hA
  change MeasurableSet[⨅ n, info (strip normal 0 (thickness n))] A at hA
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  have hm : Tendsto (fun k => s * thickness k) atTop (𝓝 0) := by
    simpa only [mul_zero,thickness] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul s
  obtain ⟨k,hk⟩ := (hm.eventually (gt_mem_nhds (show 0 < thickness n by
    unfold thickness
    positivity))).exists
  refine scaleField_info Δ hs (strip normal 0 (thickness k)) (strip normal 0 (thickness n))
    (fun x hx => ?_) (MeasurableSpace.measurableSet_iInf.mp hA k)
  change 0 - thickness k < s⁻¹ * x 0 ∧ s⁻¹ * x 0 < 0 + thickness k at hx
  change 0 - thickness n < x 0 ∧ x 0 < 0 + thickness n
  rw [zero_sub,zero_add,lt_inv_mul_iff₀ hs,inv_mul_lt_iff₀ hs,mul_neg] at hx
  rw [zero_sub,zero_add]
  exact ⟨(neg_lt_neg hk).trans hx.1,hx.2.trans hk⟩

variable {Δ} {Q : FieldLaw 2}

theorem scale_keeps (h : Scales Q Δ) {s : ℝ} (hs : 0 < s) : Keeps Q (scaleField Δ hs) := by
  refine ⟨⟨(scaleField Δ hs).measurable,?_⟩,scaleField_record Δ hs,
    scaleField_record Δ (inv_pos.mpr hs)⟩
  let b : Spacing := ⟨s⁻¹,inv_pos.mpr hs⟩
  let c := s ^ (Δ - 3)
  have e := congrArg (fun μ : FieldLaw 2 => μ.toMeasure.map (fun ω => c • ω)) (h b)
  have hm : Measurable (fun ω : Field 2 => ω.comp (Dilation.pull b)) :=
    ((Dilation.pull b).precomp ℝ).continuous.measurable
  change (Q.map (fun ω => ω.comp (Dilation.pull b))).toMeasure.map (fun ω => c • ω) =
    (Q.map (fun ω => b.val ^ (Δ-3) • ω)).toMeasure.map (fun ω => c • ω) at e
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_const_smul _).measurable hm,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable] at e
  have he : (fun ω : Field 2 => c • ω) ∘ (fun ω => b.val ^ (Δ-3) • ω) = id := by
    funext ω
    change s ^ (Δ-3) • ((s⁻¹) ^ (Δ-3) • ω) = ω
    rw [Real.inv_rpow hs.le,smul_inv_smul₀ (Real.rpow_pos_of_pos hs _).ne']
  rw [he,Measure.map_id] at e
  refine Eq.trans ?_ e
  refine congrArg (fun f => Q.toMeasure.map f) (funext fun ω => ContinuousLinearMap.ext fun f => ?_)
  change ω (c • Dilation.pull b f) = c • ω (Dilation.pull b f)
  rw [map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
