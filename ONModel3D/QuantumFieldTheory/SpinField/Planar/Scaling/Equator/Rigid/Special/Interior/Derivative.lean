module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Saturation

/-! The physical derivative at separation R is the bounded radial
raising operator divided by R. Differentiation is performed for a
single reflected point word at a time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Stress
open Selection.Letter.Packet.Field.Radial
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Compressed (act inverseShift)
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) (R : Spacing)
    {r a : Spacing} {i : Fin 3} {D : Ambient Q}

private theorem derivative_pair (hr : r.val < R.val) (X : interior Q 0 r)
    (hd : HasDerivAt (fun u : ℝ => shift s (u • QFTInfra.CFT.axis i) X.val) D 0) (w : Word) :
    let G := magneticExtension (normalizedKernel Q)
    ⟪vector G Δ w,R.val • read s R D⟫ = ⟪Word.K G Δ i w,read s R X⟫ := by
  intro G
  have hR : HasDerivAt (fun u : ℝ => R.val * u) R.val 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul R.val
  have hd' := hd.scomp_of_eq 0 hR (mul_zero _).symm
  have hL := (hasDerivAt_const (0:ℝ) (vector G Δ w)).inner ℝ
    ((read s R).hasFDerivAt.comp_hasDerivAt 0 hd')
  have hT := (word_deriv s.geometry.conformal w i).inner ℝ
    (hasDerivAt_const (0:ℝ) (read s R X))
  simp only [Function.comp_apply,inner_zero_left,add_zero,map_smul] at hL
  simp only [inner_zero_right,zero_add] at hT
  refine hL.unique (hT.congr_of_eventuallyEq ?_)
  have hm : Tendsto (fun u : ℝ => u • QFTInfra.CFT.axis (d := 2) i) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using
      (show Continuous (fun u : ℝ => u • QFTInfra.CFT.axis (d := 2) i) by fun_prop).tendsto 0
  have hs : Continuous (fun u : ℝ => r.val + QFTInfra.Foundation.radius ((R.val*u) • QFTInfra.CFT.axis (d := 2) i)) :=
    continuous_const.add (Geometry.continuous_radius.comp (show Continuous (fun u : ℝ => (R.val*u) • QFTInfra.CFT.axis (d := 2) i) by fun_prop))
  have he : r.val + QFTInfra.Foundation.radius ((R.val*(0:ℝ)) • QFTInfra.CFT.axis (d := 2) i) < R.val := by
    simpa [QFTInfra.Foundation.radius] using hr
  filter_upwards [hm.eventually (near_word w), (hs.tendsto 0).eventually_lt_const he]
    with u hw hu
  have eq : R.val⁻¹ • ((R.val*u) • QFTInfra.CFT.axis (d := 2) i) = u • QFTInfra.CFT.axis i := by
    rw [← smul_smul,inv_smul_smul₀ R.property.ne']
  have h := translate s R hr.le hu.le (w := w) (eq.symm ▸ hw) X
  rw [eq] at h
  exact h

theorem regular_lt {t : ℝ} (h : Insertion.Radial.Regular t) : t < 1 := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := h.factor
  exact (mul_le_of_le_one_left hy.1.1.le hx.1.2).trans_lt (hxy.trans_le hx.1.2)

theorem derivative (ha : Insertion.Radial.Regular a.val) (hr : r.val = R.val * a.val)
    (X : interior Q 0 r) (hd : HasDerivAt (fun u : ℝ => shift s (u • QFTInfra.CFT.axis i) X.val) D 0) :
    R.val • read s R D =
      raised (magneticExtension (normalizedKernel Q)) Δ ha.radius i (inward s 0 r X) := by
  have hr' : r.val < R.val := hr.trans_lt (mul_lt_of_lt_one_right R.property (regular_lt ha))
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  apply inner_vector_ext
  intro w
  rw [real_inner_comm,derivative_pair s R hr' X hd w,read_nested s R hr ha.radius.2,
    real_inner_comm,← lift_raw,raised_adjoint hc hb (transverse_bound hc hb) ha,K₀,lin_raw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
