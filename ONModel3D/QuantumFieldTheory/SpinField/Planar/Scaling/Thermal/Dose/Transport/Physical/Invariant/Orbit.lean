module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Strip
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical
import UniqueCFT.Analysis.Modular.Core
import UniqueCFT.Analysis.Modular.Generation.Core

/-! A self-adjoint local operator belongs to a modular invariant subalgebra
as soon as its vacuum vector belongs to the closed subalgebra orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (StandardAt)
open Complex Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M A : VonNeumannAlgebra E} {Ω : E}

/-- The vacuum vectors of an algebra. -/
@[expose] def orbit (A : VonNeumannAlgebra E) (Ω : E) : Submodule ℂ E where
  carrier := {x | ∃ X ∈ A, X Ω = x}
  zero_mem' := ⟨0,zero_mem _,rfl⟩
  add_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
    exact ⟨X + Y,add_mem hX hY,rfl⟩
  smul_mem' := by
    rintro c _ ⟨X,hX,rfl⟩
    exact ⟨c • X,A.toStarSubalgebra.smul_mem hX c,rfl⟩

variable (k : StandardAt M Ω) (ha : A ≤ M)
  (hi : ∀ t, ∀ X ∈ A, (unitary (standard k.1 k.2) t).conjStarAlgEquiv X ∈ A)

include hi in
private theorem moves {x : E} (hx : x ∈ localSpace A Ω) (t : ℝ) :
    motion (standard k.1 k.2) t x ∈ localSpace A Ω := by
  let U := unitary (standard k.1 k.2) t
  refine closure_minimal (s := (realOrbit A Ω : Set E)) (t := U ⁻¹' (localSpace A Ω : Set E))
    ?_ ((localSpace A Ω).isClosed.preimage U.continuous) hx
  rintro _ ⟨X,hX,hsa,rfl⟩
  have hΩ : U Ω = Ω := unitary_vacuum k.1 k.2 _
  have ht : IsSelfAdjoint (U.conjStarAlgEquiv X) := by rw [IsSelfAdjoint,← map_star,hsa.star_eq]
  have he := selfAdjoint_mem (hi t X hX) ht Ω
  change U.conjStarAlgEquiv X Ω ∈ _ at he
  have hv : U.symm Ω = Ω := U.symm_apply_eq.mpr hΩ.symm
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hv] at he
  exact he

include k ha hi in
private theorem real_intersection {y : E} (hy : y ∈ localSpace M Ω)
    (ho : y ∈ (orbit A Ω).topologicalClosure) : y ∈ localSpace A Ω := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let W := (localSpace A Ω).toSubmodule
  let : CompleteSpace W := (localSpace A Ω).isClosed.completeSpace_coe
  let b := y - W.starProjection y
  have hp := W.starProjection_apply_mem y
  have hb : b ∈ localSpace M Ω := (localSpace M Ω).sub_mem hy (localSpace_mono ha Ω hp)
  have hs (z : E) (hz : z ∈ localSpace A Ω) : ⟪b,z⟫_ℂ = 0 :=
    strip_orthogonal (S := standard k.1 k.2) (localSpace_mono ha Ω hz) hb
      fun t => W.starProjection_inner_eq_zero y _ (moves k hi hz t)
  have hu : ⟪b,y⟫_ℂ = 0 := by
    refine closure_minimal (s := (orbit A Ω : Set E)) (t := {z | ⟪b,z⟫_ℂ = 0}) ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) ho
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨hh,hv⟩ := split_vacuum hX Ω
    obtain ⟨v,hw,he⟩ := mem_mulI_iff.mp hv
    have h₁ := hs _ hh
    have h₂ : ⟪b,X Ω - star X Ω⟫_ℂ = 0 := by rw [he,inner_smul_right,hs _ hw,mul_zero]
    rw [inner_add_right] at h₁
    rw [inner_sub_right] at h₂
    rw [← sub_eq_zero.mp h₂,← two_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (two_ne_zero' ℂ)
  have hzero : b = 0 := inner_self_eq_zero.mp (show ⟪b,b⟫_ℂ = 0 from by
    change ⟪b,y - W.starProjection y⟫_ℂ = 0
    rw [inner_sub_right,hu,hs _ hp,sub_zero])
  exact (sub_eq_zero.mp hzero).symm ▸ hp

include k ha hi in
theorem member {Y : E →L[ℂ] E} (hy : Y ∈ M) (hs : IsSelfAdjoint Y)
    (ho : Y Ω ∈ (orbit A Ω).topologicalClosure) : Y ∈ A := by
  have hc := real_intersection k ha hi (selfAdjoint_mem hy hs Ω) ho
  obtain ⟨Z,hz,hsa,ht⟩ := realOrbit_approx hc
  refine membership_of_graph_approx k.2 hy ⟨Z,fun i => ⟨ha (hz i),hz i⟩,ht,?_⟩
  rw [hs.star_eq]
  exact ht.congr fun i => by rw [(hsa i).star_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
