module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn

/-! The finite spatial group acts on the completed radial space. Its
inverse acts by the inverse signed permutation. The action commutes
with the full contractive radial semigroup. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube

open QFTInfra.CFT Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} (hc : G.IsConformal (fun _ => Δ))

include hc

theorem spatial_word (g : Element) (a : Word) :
    spatial G Δ (matrix g) (vector G Δ a) = vector G Δ (word g a) := by
  rw [spatial_vector hc (orthogonal g), vector_word]

theorem spatial_one (v : Space G Δ) : spatial G Δ (matrix 1) v = v := by
  have he : spatial G Δ (matrix 1) = ContinuousLinearMap.id ℝ (Space G Δ) := by
    apply clm_ext_vector
    intro a
    rw [spatial_word hc, word_one, ContinuousLinearMap.id_apply]
  exact DFunLike.congr_fun he v

theorem spatial_mul (g h : Element) (v : Space G Δ) :
    spatial G Δ (matrix (g * h)) v =
      spatial G Δ (matrix g) (spatial G Δ (matrix h) v) := by
  have he : spatial G Δ (matrix (g * h)) =
      (spatial G Δ (matrix g)).comp (spatial G Δ (matrix h)) := by
    apply clm_ext_vector
    intro a
    rw [ContinuousLinearMap.comp_apply, spatial_word hc, spatial_word hc, spatial_word hc, word_mul]
  exact DFunLike.congr_fun he v

def isometry (g : Element) : Space G Δ ≃ₗᵢ[ℝ] Space G Δ where
  toFun := spatial G Δ (matrix g)
  invFun := spatial G Δ (matrix g⁻¹)
  left_inv v := by
    rw [← spatial_mul hc, inv_mul_cancel, spatial_one hc]
  right_inv v := by
    rw [← spatial_mul hc, mul_inv_cancel, spatial_one hc]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact spatial_inner hc (orthogonal g) v v

def representation : Element →* (Space G Δ ≃ₗᵢ[ℝ] Space G Δ) where
  toFun := isometry hc
  map_one' := LinearIsometryEquiv.ext (spatial_one hc)
  map_mul' g h := LinearIsometryEquiv.ext (spatial_mul hc g h)

theorem representation_vector (g : Element) (a : Word) :
    representation hc g (vector G Δ a) = vector G Δ (word g a) :=
  spatial_word hc g a

theorem representation_flow (hb : BoundedOrbit G Δ) {t : ℝ} (ht : UnitRadius t)
    (g : Element) (v : Space G Δ) :
    representation hc g (flow G Δ t v) = flow G Δ t (representation hc g v) := by
  have hf (a : Word) : flow G Δ t (vector G Δ a) =
      energy Δ a.length t • vector G Δ (ht.word a) := by
    rw [← lift_raw _ _ a, flow_lift hc hb ht, ← lift_shrink _ _ ht, shrink_raw, map_smul, lift_raw]
  have he : (spatial G Δ (matrix g)).comp (flow G Δ t) =
      (flow G Δ t).comp (spatial G Δ (matrix g)) := by
    apply clm_ext_vector
    intro a
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hf, map_smul,
      spatial_word hc, spatial_word hc, hf, length, word_shrink]
  exact DFunLike.congr_fun he v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube
end
