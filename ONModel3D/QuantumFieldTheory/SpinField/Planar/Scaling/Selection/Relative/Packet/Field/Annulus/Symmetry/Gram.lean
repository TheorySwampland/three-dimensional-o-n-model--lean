module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Word

/-! A signed word transports the complete radial pairing.
The induced map on finite combinations is isometric and extends to
the whole radial space, with the same multiplication law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Stress.Insertion.Radial
open Uniqueness.Rank.Radial
open Recovery.Letter.Restart.Symmetry (matrix point matrix_point)

variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))

def signed (Q : FieldLaw 2) (Δ : ℝ) (g : Group3) (a : Word) : space Q Δ :=
  factor g.2 a.label • vector (magneticExtension (normalizedKernel Q)) Δ (moved g a)

include s ho in
theorem signed_gram (g : Group3) (a b : Word) :
    ⟪signed Q Δ g a,signed Q Δ g b⟫ =
      ⟪vector (magneticExtension (normalizedKernel Q)) Δ a,
        vector (magneticExtension (normalizedKernel Q)) Δ b⟫ := by
  have hc := s.geometry.conformal
  have he := kernel_sign s ho g.2 (Fin.append a.label b.label) (a.joint_distinct b)
  rw [factor_append] at he
  erw [map_append g.2.perm a.label b.label] at he
  rw [signed,signed,moved,moved,real_inner_smul_left,real_inner_smul_right,
    Cube.inner_word hc]
  simp only [inner_vector hc,pairing,spin,magneticExtension_spin,recolor]
  rw [he,mul_left_comm (a.scale Δ)⁻¹ (factor g.2 a.label * factor g.2 b.label),
    mul_assoc (factor g.2 a.label) (factor g.2 b.label)]
  rfl

include s ho in
theorem signed_lin (g : Group3) (p q : Raw) :
    ⟪lin (signed Q Δ g) p,lin (signed Q Δ g) q⟫ =
      ⟪lift (magneticExtension (normalizedKernel Q)) Δ p,
        lift (magneticExtension (normalizedKernel Q)) Δ q⟫ := by
  simp only [← lin_vector,lin_combine,inner_combine,signed_gram s ho g]

include s ho in
theorem signed_norm (g : Group3) (p : Raw) :
    ‖lin (signed Q Δ g) p‖ = ‖lift (magneticExtension (normalizedKernel Q)) Δ p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,signed_lin s ho]

def linear (Q : FieldLaw 2) (Δ : ℝ) (g : Group3) : space Q Δ →L[ℝ] space Q Δ :=
  extend (lin (signed Q Δ g))

include s ho

theorem linear_lift (g : Group3) (p : Raw) :
    linear Q Δ g (lift (magneticExtension (normalizedKernel Q)) Δ p) =
      lin (signed Q Δ g) p := by
  have h : Controlled (magneticExtension (normalizedKernel Q)) Δ (lin (signed Q Δ g)) :=
    ⟨1,fun w => (signed_norm s ho g w).le.trans_eq (one_mul _).symm⟩
  exact h.eq p

theorem linear_vector (g : Group3) (a : Word) :
    linear Q Δ g (vector (magneticExtension (normalizedKernel Q)) Δ a) = signed Q Δ g a :=
  (linear_lift s ho g (raw a)).trans (lin_raw _ _)

theorem linear_norm (g : Group3) (v : space Q Δ) : ‖linear Q Δ g v‖ = ‖v‖ := by
  refine (dense_lift (magneticExtension (normalizedKernel Q)) Δ).induction_on
    (p := fun x => ‖linear Q Δ g x‖ = ‖x‖) v
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun p => ?_)
  rw [linear_lift s ho,signed_norm s ho]

theorem linear_one (v : space Q Δ) : linear Q Δ 1 v = v := by
  have he : linear Q Δ 1 = ContinuousLinearMap.id ℝ (space Q Δ) := by
    apply clm_ext_vector
    intro a
    rw [linear_vector s ho,signed,moved_one,Prod.snd_one,factor_one,one_smul]
    rfl
  exact DFunLike.congr_fun he v

theorem linear_mul (g h : Group3) (v : space Q Δ) :
    linear Q Δ (g*h) v = linear Q Δ g (linear Q Δ h v) := by
  have he : linear Q Δ (g*h) = (linear Q Δ g).comp (linear Q Δ h) := by
    apply clm_ext_vector
    intro a
    rw [ContinuousLinearMap.comp_apply,linear_vector s ho,linear_vector s ho,signed,signed,
      map_smul,linear_vector s ho,signed,moved_mul,moved_label,Prod.snd_mul,factor_mul,mul_smul]
    rfl
  exact DFunLike.congr_fun he v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
