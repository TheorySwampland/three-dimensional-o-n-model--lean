module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Copy

/-! Link two copies by the same annular contraction while exchanging their two exterior coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Far

open Matrix Light.Wave
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Group the two unmeasured coordinates together. -/
def pairing (e : ((I × J) × (I × J)) ≃ ((I × J) × (I × J))) :
    (K × K) × ((I × J) × (I × J)) ≃ ((I × J) × K) × ((I × J) × K) where
  toFun p := (((e.symm p.2).1,p.1.1),((e.symm p.2).2,p.1.2))
  invFun p := ((p.1.2,p.2.2),e (p.1.1,p.2.1))
  left_inv p := by simp
  right_inv p := by simp

def arrange (e : ((I × J) × (I × J)) ≃ ((I × J) × (I × J))) :
    Space (K × K) ((I × J) × (I × J)) ≃ₗᵢ[ℂ] (Space ((I × J) × K) ((I × J) × K)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pairing (K := K) e)

def table (v x : (Space (I × J) K)) : Matrix (K × K) ((I × J) × (I × J)) ℂ :=
  Matrix.of fun (b : K × K) (q : ((I × J) × (I × J))) => x (q.1,b.1) * v (q.2,b.2)

/-- First couple the two unmeasured parts, then exchange the far parts. -/
def link (v : (Space (I × J) K)) (hv : ‖v‖ = 1) (W : (Matrix (K × K) (K × K) ℂ)) : (Space (I × J) K) →L[ℂ] (Space ((I × J) × K) ((I × J) × K)) :=
  let a : (Space (I × J) K) →L[ℂ] (Space ((I × J) × K) ((I × J) × K)) := (copy v hv).toContinuousLinearMap
  let b : (Space ((I × J) × K) ((I × J) × K)) →L[ℂ] Space (K × K) ((I × J) × (I × J)) :=
    (arrange (K := K) (Equiv.refl ((I × J) × (I × J)))).symm.toLinearIsometry.toContinuousLinearMap
  let c : Space (K × K) ((I × J) × (I × J)) →L[ℂ] Space (K × K) ((I × J) × (I × J)) := rows ((I × J) × (I × J)) W
  let d : Space (K × K) ((I × J) × (I × J)) →L[ℂ] (Space ((I × J) × K) ((I × J) × K)) :=
    (arrange (K := K) (exchange I J)).toLinearIsometry.toContinuousLinearMap
  d.comp (c.comp (b.comp a))

variable (v : (Space (I × J) K)) (hv : ‖v‖ = 1) (W : (Matrix (K × K) (K × K) ℂ))

theorem link_apply (x : (Space (I × J) K)) :
    link v hv W x = arrange (K := K) (exchange I J) (embed (W * table v x)) := by
  have he : (arrange (K := K) (Equiv.refl ((I × J) × (I × J)))).symm (copy v hv x) = embed (table v x) := rfl
  change arrange (K := K) (exchange I J) (rows ((I × J) × (I × J)) W
    ((arrange (K := K) (Equiv.refl ((I × J) × (I × J)))).symm (copy v hv x))) = _
  rw [he,rows_embed]

theorem link_le : ‖link v hv W‖ ≤ ‖W‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hn : ‖rows ((I × J) × (I × J)) W‖ ≤ ‖W‖ := norm_right _
  change ‖arrange (K := K) (exchange I J) (rows ((I × J) × (I × J)) W
    ((arrange (K := K) (Equiv.refl ((I × J) × (I × J)))).symm (copy v hv x)))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((rows ((I × J) × (I × J)) W).le_of_opNorm_le hn _).trans_eq
    (by rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map])

variable (A : Matrix K (I × J) ℂ) (ha : ‖embed Aᵀ‖ = 1)

theorem link_error :
    ‖link (embed Aᵀ) ha W (embed Aᵀ) - copy (embed Aᵀ) ha (embed Aᵀ)‖ =
    ‖embed (W * (A ⊗ₖ A) - (A ⊗ₖ A).submatrix id (exchange I J))‖ := by
  have hc : copy (embed Aᵀ) ha (embed Aᵀ) =
      arrange (K := K) (exchange I J) (embed ((A ⊗ₖ A).submatrix id (exchange I J))) := rfl
  have ht : table (embed Aᵀ) (embed Aᵀ) = A ⊗ₖ A := rfl
  rw [link_apply,ht,hc,← map_sub,LinearIsometryEquiv.norm_map]
  rfl

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
