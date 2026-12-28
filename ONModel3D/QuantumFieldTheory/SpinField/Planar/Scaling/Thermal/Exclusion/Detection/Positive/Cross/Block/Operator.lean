module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Bessel

/-! An operator compressed between two orthogonal families.
The series converges on each vector and never increases the norm,
including for infinitely many labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter Function
open scoped InnerProductSpace Topology

variable {Λ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q : Λ → E →L[ℝ] E}

namespace Projections

variable (h : Projections p) (k : Projections q) (T : E →L[ℝ] E)
include h k

theorem block_bound (x : E) (s : Finset Λ) :
    ∑ i ∈ s, ‖p i (T (q i x))‖^2 ≤ (‖T‖ * ‖x‖)^2 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (k.bessel x s) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((h.contract i _).trans (T.le_opNorm _)) _

variable [CompleteSpace E]

theorem summable (x : E) : Summable (fun i => p i (T (q i x))) :=
  (h.orthogonal.summable_iff_norm_sq_summable
    (fun i => ⟨_,T (q i x),rfl⟩)).mpr
    (summable_of_sum_le (fun _ => sq_nonneg _) (h.block_bound k T x))

theorem series_bound (x : E) : ‖∑' i, p i (T (q i x))‖ ≤ ‖T‖ * ‖x‖ := by
  refine le_of_tendsto ((h.summable k T x).hasSum.norm) (.of_forall fun s => ?_)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [h.sum_norm (fun i => T (q i x))]
  exact h.block_bound k T x s

def linear : E →ₗ[ℝ] E where
  toFun x := ∑' i, p i (T (q i x))
  map_add' x y := by
    simpa only [map_add] using ((h.summable k T x).tsum_add (h.summable k T y))
  map_smul' c x := by
    simp only [map_smul,RingHom.id_apply]
    exact (h.summable k T x).tsum_const_smul c

def blocks : E →L[ℝ] E :=
  (h.linear k T).mkContinuous ‖T‖ (h.series_bound k T)

theorem blocks_sum (x : E) : HasSum (fun i => p i (T (q i x))) (h.blocks k T x) :=
  (h.summable k T x).hasSum

theorem norm_blocks : ‖h.blocks k T‖ ≤ ‖T‖ :=
  (h.blocks k T).opNorm_le_bound (norm_nonneg _) (h.series_bound k T)

end Projections
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
