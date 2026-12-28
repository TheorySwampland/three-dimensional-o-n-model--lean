module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Rigid

/-! Centre-preserving rigid motions act on the full magnetic law.
The direction used below sends a test to its pushforward, so the
measured probe transforms in the same direction as the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Scaling.Transformation.Similarity
open Critical.Interaction (Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)
open Matrix

variable (x : Point 2) (Q : Tensor) (hQ : Qᵀ * Q = 1)

theorem transpose_orthogonal (h : Qᵀ * Q = 1) : (Qᵀ)ᵀ * Qᵀ = 1 := by
  rw [transpose_transpose]
  exact mul_eq_one_comm.mp h

def pull : SpinTest 2 →L[ℝ] SpinTest 2 := rigid Q hQ (x - Q *ᵥ x)

theorem pull_apply (f : SpinTest 2) (y : Point 2) :
    pull x Q hQ f y = f (Q *ᵥ (y-x) + x) := by
  rw [pull, rigid_apply, mulVec_sub]
  exact congrArg f (by abel)

theorem pull_inverse (f : SpinTest 2) :
    pull x Q hQ (pull x Qᵀ (transpose_orthogonal Q hQ) f) = f := by
  apply SchwartzMap.ext
  intro y
  rw [pull_apply,pull_apply,add_sub_cancel_right,mulVec_mulVec,hQ,one_mulVec,sub_add_cancel]

theorem pull_left (f : SpinTest 2) :
    pull x Qᵀ (transpose_orthogonal Q hQ) (pull x Q hQ f) = f := by
  apply SchwartzMap.ext
  intro y
  rw [pull_apply,pull_apply,add_sub_cancel_right,mulVec_mulVec,
    mul_eq_one_comm.mp hQ,one_mulVec,sub_add_cancel]

def motion : Field 2 ≃ᵐ Field 2 where
  toFun ω := ω.comp (pull x Qᵀ (transpose_orthogonal Q hQ))
  invFun ω := ω.comp (pull x Q hQ)
  left_inv ω := by
    apply ContinuousLinearMap.ext
    intro f
    exact congrArg ω (pull_left x Q hQ f)
  right_inv ω := by
    apply ContinuousLinearMap.ext
    intro f
    exact congrArg ω (pull_inverse x Q hQ f)
  measurable_toFun := ((pull x Qᵀ (transpose_orthogonal Q hQ)).precomp ℝ).continuous.measurable
  measurable_invFun := ((pull x Q hQ).precomp ℝ).continuous.measurable

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem motion_preserving (hm : RegularLaw μ) (hw : Reconstructs μ M W) :
    MeasurePreserving (motion x Q hQ) μ.toMeasure μ.toMeasure :=
  ⟨(motion x Q hQ).measurable, congrArg ProbabilityMeasure.toMeasure
    (rigid_law Qᵀ (transpose_orthogonal Q hQ) (x - Qᵀ *ᵥ x) hm hw)⟩

theorem motion_eval (i : Fin 4) (s : Bool) (ω : Field 2) (a : Fin 2) (f : RealTest) :
    motion x (frame i s) (frame_orthogonal i s) ω (componentTest a f) =
      ω (componentTest a (moved x i s f)) := by
  refine congrArg ω ?_
  apply SchwartzMap.ext
  intro y
  erw [pull_apply, componentTest_apply, componentTest_apply]
  change f ((frame i s)ᵀ *ᵥ (y-x) + x) • _ = f ((frame i s)ᵀ *ᵥ (y-x) - -x) • _
  rw [sub_neg_eq_add]

theorem motion_probe (i : Fin 4) (s : Bool) (hm : RegularLaw μ) (hw : Reconstructs μ M W)
    (a : Fin 2) (f g : RealTest) :
    ∀ᵐ ω ∂μ.toMeasure,
      probe hm.products f g a (motion x (frame i s) (frame_orthogonal i s) ω) =
        probe hm.products (moved x i s f) (moved x i s g) a ω := by
  have hp := motion_preserving x (frame i s) (frame_orthogonal i s) hm hw
  filter_upwards [hp.quasiMeasurePreserving.ae
    (product_ae hm.products ![componentTest a f,componentTest a g]),
    product_ae hm.products ![componentTest a (moved x i s f),componentTest a (moved x i s g)]]
      with ω hu hv
  refine hu.trans (Eq.trans ?_ hv.symm)
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrArg₂ (· * ·) (motion_eval x i s ω a f) (motion_eval x i s ω a g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
