module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabLimit

/-! A limit of real slab vectors has a real measurable representative in the time-zero record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Filter MeasureTheory
open Critical.Rotation (Plane)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_parts realPart imagPart realPart_mem)
open scoped ContDiff Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2}

private theorem fieldLeg_imagPart_zero (hm : RepresentsMoments Q M) (F : RealTest) :
    imagPart (fieldLeg hm F) = 0 := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLp' (fieldLeg hm F), fieldLeg_apply hm F,
    Lp.coeFn_zero ℝ 2 Q.toMeasure] with w hi hF hzero
  exact hi.trans ((congrArg Complex.im hF).trans ((Complex.ofReal_im _).trans hzero.symm))

theorem slab_trace_real (hm : RepresentsMoments Q M) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {Y : Recovery.Plane.space Q}
    (hY : Tendsto (fun n => fieldLeg hm (slabTest n hf hfc)) atTop (𝓝 Y.val)) :
    ∃ Y₀ : Field 2 → ℝ, StronglyMeasurable[zeroRecord] Y₀ ∧
      ⇑Y.val =ᵐ[Q.toMeasure] fun w => (Y₀ w : ℂ) := by
  have hi : Tendsto (fun n => imagPart (fieldLeg hm (slabTest n hf hfc))) atTop (𝓝 (imagPart Y.val)) :=
    ((Complex.imCLM.compLpL 2 Q.toMeasure).continuous.tendsto _).comp hY
  have hz : imagPart Y.val = 0 := tendsto_nhds_unique hi
    (tendsto_const_nhds.congr fun n => (fieldLeg_imagPart_zero hm (slabTest n hf hfc)).symm)
  have hzero : complexVector (0 : Lp ℝ 2 Q.toMeasure) = 0 :=
    map_zero (Complex.ofRealCLM.compLpL 2 Q.toMeasure)
  have hreal : complexVector (realPart Y.val) = Y.val := by
    simpa only [hz, hzero, smul_zero, add_zero] using complexVector_parts Y.val
  have hmem : realPart Y.val ∈ lpMeas ℝ ℝ zeroRecord 2 Q.toMeasure := realPart_mem Y.property
  obtain ⟨Y₀,hmeas,hae⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hmem
  refine ⟨Y₀,hmeas,?_⟩
  rw [← hreal]
  exact (Complex.ofRealCLM.coeFn_compLp' (realPart Y.val)).trans (hae.fun_comp Complex.ofRealCLM)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
