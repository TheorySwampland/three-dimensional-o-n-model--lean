module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Dominate

/-! A vector state dominated by a positive form is the image of
the generating GNS vector by a contraction intertwining the two
representations. This also works when the positive form has a kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align

open ContinuousLinearMap
open UniformSpace (Completion)
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def start (f : A →ₚ[ℂ] ℂ) : f.GNS := (f.toPreGNS 1 : f.PreGNS)

theorem start_norm (f : A →ₚ[ℂ] ℂ) : ‖start f‖^2 = (f 1).re := by
  have he := (Complex.nonneg_iff.mp (f.map_nonneg (zero_le_one (α := A)))).1
  rw [start,Completion.norm_coe,f.preGNS_norm_def,f.ofPreGNS_toPreGNS,star_one,one_mul,
    Real.sq_sqrt he]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (f : A →ₚ[ℂ] ℂ) (x : H)

theorem contract (hx : ∀ a, ‖π a x‖^2 ≤ (f (star a * a)).re) :
    ∃ T : f.GNS →L[ℂ] H, ‖T‖ ≤ 1 ∧ T (start f) = x ∧
      ∀ a, π a ∘L T = T ∘L f.gnsStarAlgHom a := by
  let L : f.PreGNS →ₗ[ℂ] H :=
    { toFun := fun z => π (f.ofPreGNS z) x
      map_add' := fun z w => by rw [map_add,map_add,add_apply]
      map_smul' := fun c z => by rw [map_smul,map_smul,smul_apply,RingHom.id_apply] }
  have hL (z : f.PreGNS) : ‖L z‖ ≤ 1 * ‖z‖ := by
    rw [one_mul,f.preGNS_norm_def]
    exact Real.le_sqrt_of_sq_le (hx _)
  let T := (L.mkContinuous 1 hL).fromCompletion
  have hT (z : f.PreGNS) : T z = π (f.ofPreGNS z) x :=
    (L.mkContinuous 1 hL).fromCompletion_apply_coe z
  refine ⟨T,?_,?_,fun a => ?_⟩
  · apply opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    refine Completion.induction_on w (isClosed_le T.continuous.norm continuous_norm) ?_
    intro z
    rw [hT,Completion.norm_coe]
    exact (hL z).trans_eq (one_mul _)
  · rw [start,hT,f.ofPreGNS_toPreGNS,map_one,one_apply_eq_self]
  apply ContinuousLinearMap.ext
  intro w
  refine Completion.induction_on w
    (isClosed_eq (π a ∘L T).continuous (T ∘L f.gnsStarAlgHom a).continuous) ?_
  intro z
  rw [comp_apply,comp_apply,hT]
  change π a (π (f.ofPreGNS z) x) = T (f.gnsNonUnitalStarAlgHom a z)
  rw [f.gnsNonUnitalStarAlgHom_apply_coe,hT]
  change π a (π (f.ofPreGNS z) x) = π (a * f.ofPreGNS z) x
  rw [map_mul,mul_apply_eq_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align
end
