module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Move

/-! A scalar derivative on a fixed ball for any local L² vector.
The physical translate itself need not be differentiable in L². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical QFTInfra.Foundation QFTInfra.CFT Filter Stress Stress.Insertion.Radial
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) (R : Spacing)
    {r a : Spacing} (ha : Insertion.Radial.Regular a.val) (i : Fin 3)

def speed : space Q Δ →L[ℝ] space Q Δ :=
  R.val⁻¹ • raised (magneticExtension (normalizedKernel Q)) Δ ha.radius i

private theorem origin (hr : r.val = R.val * a.val) (X : interior Q 0 r) (w : Word) :
    let z := vector (magneticExtension (normalizedKernel Q)) Δ w
    HasDerivAt (fun t : ℝ => ⟪z,read s R (shift s (t • QFTInfra.CFT.axis i) X.val)⟫)
      ⟪z,speed (Q := Q) (Δ := Δ) R ha i (read s r X)⟫ 0 := by
  intro z
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have hm : HasDerivAt (fun t : ℝ => R.val⁻¹ * t) R.val⁻¹ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul R.val⁻¹
  have hp := (word_deriv hc w i).scomp_of_eq 0 hm (mul_zero _).symm
  have hd := hp.inner ℝ (hasDerivAt_const (0:ℝ) (read s R X))
  simp only [Function.comp_apply,inner_zero_right,zero_add,real_inner_smul_left] at hd
  have h' : r.val < R.val := hr.trans_lt (mul_lt_of_lt_one_right R.property (regular_lt ha))
  unfold z
  rw [speed,smul_apply,real_inner_smul_right,real_inner_comm,
    ← lift_raw,raised_adjoint hc hb (transverse_bound hc hb) ha,K₀,lin_raw,
    read_ball,← read_nested s R hr ha.radius.2,real_inner_comm]
  refine hd.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun t : ℝ => (R.val⁻¹*t) • QFTInfra.CFT.axis (d := 2) i) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,zero_smul] using
      (show Continuous (fun t : ℝ => (R.val⁻¹*t) • QFTInfra.CFT.axis (d := 2) i) by fun_prop).tendsto 0
  have hu : Continuous (fun t : ℝ => r.val + radius (t • QFTInfra.CFT.axis (d := 2) i)) :=
    continuous_const.add (Geometry.continuous_radius.comp
      (show Continuous (fun t : ℝ => t • QFTInfra.CFT.axis (d := 2) i) by fun_prop))
  have he : r.val + radius ((0:ℝ) • QFTInfra.CFT.axis (d := 2) i) < R.val := by
    simpa [radius] using h'
  filter_upwards [ht.eventually (near_word w), (hu.tendsto 0).eventually_lt_const he]
    with t hw h
  rw [← smul_smul] at hw
  exact (translate s R h'.le h.le hw X).trans (by rw [smul_smul])

theorem speed_at (hr : r.val = R.val * a.val) (X : Ambient Q) (t : ℝ)
    (hx : shift s (t • QFTInfra.CFT.axis i) X ∈ interior Q 0 r) (w : Word) :
    let z := vector (magneticExtension (normalizedKernel Q)) Δ w
    HasDerivAt (fun u : ℝ => ⟪z,read s R (shift s (u • QFTInfra.CFT.axis i) X)⟫)
      ⟪z,speed (Q := Q) (Δ := Δ) R ha i (read s r (shift s (t • QFTInfra.CFT.axis i) X))⟫ t := by
  intro z
  have he := (origin s R ha i hr ⟨_,hx⟩ w).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  simpa only [Function.comp_def,one_smul,shift_add,← add_smul,sub_add_cancel] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
