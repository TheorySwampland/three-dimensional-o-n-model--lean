module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Cylinder

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face

open Critical MeasureTheory
open Recovery.Plane (space)
open Recovery.Plane.Transport (record tests total)
open Recovery.Plane.Embedding (realVector)
open Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (realPart imagPart complexVector realPart_mem imagPart_mem
  complexVector_parts complexVector_inner)
open scoped ComplexInnerProductSpace

variable {μ : FieldLaw 2} {M : ℝ} {x : space μ}

private theorem extend
    (h : ∀ (y : Lp ℝ 2 μ.toMeasure) (hy : y ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
      (C : ℝ), 0 ≤ C → (∀ᵐ ω ∂μ.toMeasure, |y ω| ≤ C) →
      ⟪x,realVector y hy⟫.im = 0 ∧ |⟪x,realVector y hy⟫.re| ≤ M * ‖y‖)
    (y : Lp ℝ 2 μ.toMeasure) (hy : y ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) :
    ⟪x.val,complexVector y⟫.im = 0 ∧ |⟪x.val,complexVector y⟫.re| ≤ M * ‖y‖ := by
  let T := (record μ.toMeasure zeroRecord_le).starProjection
  let F (z : Lp ℝ 2 μ.toMeasure) := ⟪x.val,complexVector (T z)⟫
  have hc : Continuous F := continuous_const.inner
    ((Complex.ofRealCLM.compLpL 2 μ.toMeasure).continuous.comp T.continuous)
  let A := {z : Lp ℝ 2 μ.toMeasure | (F z).im = 0 ∧ |(F z).re| ≤ M * ‖T z‖}
  have ha : IsClosed A := (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
    (isClosed_le (Complex.continuous_re.comp hc).abs (continuous_const.mul T.continuous.norm))
  have hb : tests μ ⊆ A := by
    rintro z ⟨Z,hZ,hz⟩
    obtain ⟨c,hc',hb⟩ := hZ.bounded
    refine h (T z) ((record μ.toMeasure zeroRecord_le).starProjection_apply_mem z) c hc'.le
      (Recovery.Plane.Contact.bounded_projection zeroRecord_le ?_)
    filter_upwards [hz] with ω hω
    exact (congrArg abs hω).trans_le ((Real.norm_eq_abs _).symm.trans_le (hb ω))
  have he : T y = y := Submodule.starProjection_eq_self_iff.mpr hy
  have hg : y ∈ A := closure_minimal hb ha (total μ y)
  simpa only [A,Set.mem_ofPred_eq,F,he] using hg

private theorem norm_complexVector (y : Lp ℝ 2 μ.toMeasure) :
    ‖complexVector y‖ = ‖y‖ := by
  have he := complexVector_inner y y
  rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_inj] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

/-- The mirror vector comes from a real input. Testing bounded real
readings therefore recovers the norm of its full complex image. -/
theorem norm_of_bounded (hM : 0 ≤ M)
    (h : ∀ (y : Lp ℝ 2 μ.toMeasure) (hy : y ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
      (C : ℝ), 0 ≤ C → (∀ᵐ ω ∂μ.toMeasure, |y ω| ≤ C) →
      ⟪x,realVector y hy⟫.im = 0 ∧ |⟪x,realVector y hy⟫.re| ≤ M * ‖y‖) :
    ‖x‖ ≤ M := by
  let a := realPart x.val
  let b := imagPart x.val
  have hx : x.val = complexVector a + Complex.I • complexVector b :=
    (complexVector_parts _).symm
  have hz : ⟪x.val,complexVector b⟫.im = 0 := (extend h b (imagPart_mem x.property)).1
  rw [hx,inner_add_left,inner_smul_left,complexVector_inner,complexVector_inner] at hz
  have hb : b = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simpa only [Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,
      Complex.conj_im,Complex.I_im,zero_add,mul_zero,neg_one_mul,
      neg_eq_zero] using hz
  have ha : x.val = complexVector a := by
    rw [hb,show complexVector (0 : Lp ℝ 2 μ.toMeasure) = 0 from
      norm_eq_zero.mp (by rw [norm_complexVector,norm_zero]),smul_zero,add_zero] at hx
    exact hx
  have ht : |⟪x.val,complexVector a⟫.re| ≤ M * ‖a‖ := (extend h a (realPart_mem x.property)).2
  rw [ha,complexVector_inner,Complex.ofReal_re,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),sq] at ht
  change ‖x.val‖ ≤ M
  rw [ha,norm_complexVector]
  obtain ha'|ha' := (norm_nonneg a).eq_or_lt
  · exact ha'.symm.trans_le hM
  exact le_of_mul_le_mul_right ht ha'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face
end
