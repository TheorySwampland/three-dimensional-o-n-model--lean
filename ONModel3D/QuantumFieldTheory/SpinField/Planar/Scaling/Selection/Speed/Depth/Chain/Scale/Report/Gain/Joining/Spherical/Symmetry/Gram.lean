module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Kernel

/-! The sign and cube permutations act by isometries on finite combinations and hence on the magnetic completion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)

open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Symmetry

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial
open Recovery.Letter.Restart.Symmetry (matrix matrix_point)
open Letter.Packet.Field.Annulus.Symmetry (moved moved_one moved_mul moved_label
  moved_shrink cube matrix_cube recolor factor_append factor_mul factor_one Axis)

variable (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)


def signed (K : Kernel 2) (Δ : ℝ) (g : Group3) (a : Word) : Hall K Δ :=
  factor g.2 a.label • vector (magneticExtension K) Δ (moved g a)

include s ho in
theorem signed_gram (g : Group3) (a b : Word) :
    ⟪signed K Δ g a,signed K Δ g b⟫ =
      ⟪vector (magneticExtension K) Δ a,
        vector (magneticExtension K) Δ b⟫ := by
  have hc := s.conformal
  have he := kernel_sign s ho g.2 (Fin.append a.label b.label) (a.joint_distinct b)
  rw [factor_append] at he
  erw [map_append g.2.perm a.label b.label] at he
  rw [signed,signed,moved,moved,real_inner_smul_left,real_inner_smul_right,
    Cube.inner_word hc]
  simp only [inner_vector hc,Insertion.Radial.pairing,spin,magneticExtension_spin,recolor]
  rw [he,mul_left_comm (a.scale Δ)⁻¹ (factor g.2 a.label * factor g.2 b.label),
    mul_assoc (factor g.2 a.label) (factor g.2 b.label)]
  rfl

include s ho in
theorem signed_lin (g : Group3) (p q : Raw) :
    ⟪lin (signed K Δ g) p,lin (signed K Δ g) q⟫ =
      ⟪lift (magneticExtension K) Δ p,
        lift (magneticExtension K) Δ q⟫ := by
  simp only [← lin_vector,lin_combine,inner_combine,signed_gram s ho g]

include s ho in
theorem signed_norm (g : Group3) (p : Raw) :
    ‖lin (signed K Δ g) p‖ = ‖lift (magneticExtension K) Δ p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,signed_lin s ho]

def linear (K : Kernel 2) (Δ : ℝ) (g : Group3) : Hall K Δ →L[ℝ] Hall K Δ :=
  extend (lin (signed K Δ g))

include s ho

theorem linear_lift (g : Group3) (p : Raw) :
    linear K Δ g (lift (magneticExtension K) Δ p) =
      lin (signed K Δ g) p := by
  have h : Controlled (magneticExtension K) Δ (lin (signed K Δ g)) :=
    ⟨1,fun w => (signed_norm s ho g w).le.trans_eq (one_mul _).symm⟩
  exact h.eq p

theorem linear_vector (g : Group3) (a : Word) :
    linear K Δ g (vector (magneticExtension K) Δ a) = signed K Δ g a :=
  (linear_lift s ho g (raw a)).trans (lin_raw _ _)

theorem linear_norm (g : Group3) (v : Hall K Δ) : ‖linear K Δ g v‖ = ‖v‖ := by
  refine (dense_lift (magneticExtension K) Δ).induction_on
    (p := fun x => ‖linear K Δ g x‖ = ‖x‖) v
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun p => ?_)
  rw [linear_lift s ho,signed_norm s ho]

theorem linear_one (v : Hall K Δ) : linear K Δ 1 v = v := by
  have he : linear K Δ 1 = ContinuousLinearMap.id ℝ (Hall K Δ) := by
    apply clm_ext_vector
    intro a
    rw [linear_vector s ho,signed,moved_one,Prod.snd_one,factor_one,one_smul]
    rfl
  exact DFunLike.congr_fun he v

theorem linear_mul (g h : Group3) (v : Hall K Δ) :
    linear K Δ (g*h) v = linear K Δ g (linear K Δ h v) := by
  have he : linear K Δ (g*h) = (linear K Δ g).comp (linear K Δ h) := by
    apply clm_ext_vector
    intro a
    rw [ContinuousLinearMap.comp_apply,linear_vector s ho,linear_vector s ho,signed,signed,
      map_smul,linear_vector s ho,signed,moved_mul,moved_label,Prod.snd_mul,factor_mul,mul_smul]
    rfl
  exact DFunLike.congr_fun he v

end Symmetry

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
