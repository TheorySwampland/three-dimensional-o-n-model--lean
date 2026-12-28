module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Raw

/-! # Two-point consequences of the total conformal flux

Take the second insertion as the origin. At the first insertion each
conformal velocity is expanded in the local displacement. Only the
total flux for rotations and special conformal velocities is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The special conformal generator at the origin. -/
def lower (A : Action E) (b : Space) : Module.End ℝ E :=
  b 0 • A.K 0 + b 1 • A.K 1 + b 2 • A.K 2

/-- The action of a rotation on a pair with its second slot at the origin. -/
def spinAt (A : Action E) (z u : Space) (x : E) :=
  along A u x + shift A (axialCross z u) x

/-- The special conformal generator expanded at the point `z`. -/
def lowerAt (A : Action E) (z b : Space) (x : E) :=
  lower A b x + (2*⟪z,b⟫_ℝ) • A.D x + (2:ℝ) • along A (axialCross z b) x +
    shift A ((2*⟪z,b⟫_ℝ) • z - ‖z‖^2 • b) x

structure Total (A : Action E) (G : Space → Form E) : Prop where
  rotation : ∀ z ≠ 0, ∀ u x y, G z (spinAt A z u x) y + G z x (along A u y) = 0
  special : ∀ z ≠ 0, ∀ b x y, G z (lowerAt A z b x) y + G z x (lower A b y) = 0

variable {A : Action E} {G : Space → Form E} {x y : E} {z : Space} {d : ℝ}

theorem lower_kill (hx : A.Primary d x) (u : Space) : lower A u x = 0 := by
  simp [lower,hx.kill]

theorem shift_smul (A : Action E) (s : ℝ) (u : Space) :
    shift A (s • u) = s • shift A u := by
  simp only [shift,PiLp.smul_apply,smul_eq_mul,smul_add,smul_smul]

theorem scale_normal (hz : z ≠ 0) : ‖z‖ • normal z = z := by
  rw [normal,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

private theorem scale_left (s : ℝ) (u v : Space) :
    axialCross (s • u) v = s • axialCross u v := by
  simp [axialCross,WithLp.ofLp_smul,map_smul,WithLp.toLp_smul]

private theorem scale_right (s : ℝ) (u v : Space) :
    axialCross u (s • v) = s • axialCross u v := by
  simp [axialCross,WithLp.ofLp_smul,map_smul,WithLp.toLp_smul]

private theorem cross_scale (hz : z ≠ 0) (u : Space) :
    axialCross z u = ‖z‖ • axialCross (normal z) u := by
  rw [← scale_left,scale_normal hz]

/-- Reflection of the special conformal parameter in the plane normal to
the separation. -/
private def parameter (z u : Space) : Space :=
  u - (2*⟪normal z,u⟫_ℝ) • normal z

private theorem dot_parameter (hz : z ≠ 0) (u : Space) :
    ⟪z,parameter z u⟫_ℝ = -‖z‖ * ⟪normal z,u⟫_ℝ := by
  calc
    _ = ⟪‖z‖ • normal z,parameter z u⟫_ℝ := by rw [scale_normal hz]
    _ = _ := by
      rw [real_inner_smul_left,parameter,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,normal_length hz]
      ring

private theorem cross_parameter (hz : z ≠ 0) (u : Space) :
    axialCross z (parameter z u) = ‖z‖ • axialCross (normal z) u := by
  rw [cross_scale hz]
  simp [axialCross,parameter]

private theorem value_parameter (hz : z ≠ 0) (u : Space) :
    (2*⟪z,parameter z u⟫_ℝ) • z - ‖z‖^2 • parameter z u = (-‖z‖^2) • u := by
  rw [dot_parameter hz]
  calc
    _ = (2*(-‖z‖ * ⟪normal z,u⟫_ℝ)) • (‖z‖ • normal z) -
          ‖z‖^2 • parameter z u := by rw [scale_normal hz]
    _ = _ := by unfold parameter; module

namespace Total

theorem translate (h : Total A G) (hx : A.Primary d x) (hy : A.Primary d y)
    (hz : z ≠ 0) (u : Space) :
    G z (shift A u x) y =
      2/‖z‖ * (G z (tangent A z u x) y - d * ⟪normal z,u⟫_ℝ * G z x y) := by
  have he := h.special z hz (parameter z u) x y
  rw [lowerAt,lower_kill hx,lower_kill hy,hx.eigen,value_parameter hz,
    dot_parameter hz,cross_parameter hz,shift_smul,along_smul] at he
  simp only [map_zero,add_zero,zero_add,map_add,map_smul,LinearMap.smul_apply,
    LinearMap.add_apply,smul_eq_mul] at he
  have hp := norm_pos_iff.mpr hz
  unfold tangent
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [show ‖z‖^2 * (2/‖z‖ * (G z (along A (axialCross (normal z) u) x) y -
      d * ⟪normal z,u⟫_ℝ * G z x y)) = 2*‖z‖ *
      (G z (along A (axialCross (normal z) u) x) y - d * ⟪normal z,u⟫_ℝ * G z x y) by
    field_simp]
  linarith only [he]

private theorem orthogonal (hz : z ≠ 0) (u : Space) :
    ⟪normal z,axialCross z u⟫_ℝ = 0 := by
  rw [cross_scale hz,real_inner_smul_right,cross_perp,mul_zero]

private theorem double (hz : z ≠ 0) (u : Space) :
    tangent A z (axialCross z (axialCross (normal z) u)) =
      (-‖z‖) • tangent A z u := by
  rw [tangent,tangent,cross_scale hz,scale_right,cross_twice (normal_length hz),
    cross_perp,zero_smul,zero_sub,smul_neg,← neg_smul,along_smul]

theorem tangent_symm (h : Total A G) (hx : A.Primary d x) (hy : A.Primary d y)
    (hz : z ≠ 0) (u : Space) :
    G z (tangent A z u x) y = G z x (tangent A z u y) := by
  have he := h.rotation z hz (axialCross (normal z) u) x y
  rw [spinAt,map_add,LinearMap.add_apply,h.translate hx hy hz,orthogonal hz,
    double hz,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    mul_zero,zero_mul,sub_zero] at he
  have hp := norm_pos_iff.mpr hz
  rw [show 2/‖z‖ * (-‖z‖ * G z (tangent A z u x) y) =
      -2 * G z (tangent A z u x) y by field_simp] at he
  unfold tangent at he ⊢
  linarith only [he]

theorem axial_skew (h : Total A G) (hz : z ≠ 0) (x y : E) :
    G z (axis A z x) y = -G z x (axis A z y) := by
  have he := h.rotation z hz (normal z) x y
  have hzero : axialCross z (normal z) = 0 := by rw [cross_scale hz]; simp [axialCross]
  have hh : shift A 0 = 0 := by simp [shift]
  rw [spinAt,hzero,hh,LinearMap.zero_apply,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

end Total
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
