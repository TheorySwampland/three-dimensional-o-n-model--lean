module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Projection
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Block averages and normalized block coordinates in longitudinal-zero/sparse.md,
lines 46–48 and 74–83. The labels need not all occur. An empty fiber contributes
zero to the coordinate vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open scoped Classical InnerProductSpace

variable {I J J₀ : Type*} [Fintype I]

def blockFiber (π : I → J) (j : J) : Finset I := Finset.univ.filter fun i => π i = j

theorem mem_blockFiber {π : I → J} {j : J} {i : I} : i ∈ blockFiber π j ↔ π i = j := by
  simp [blockFiber]

theorem blockFiber_nonempty (π : I → J) (i : I) : (blockFiber π (π i)).Nonempty :=
  ⟨i, mem_blockFiber.mpr rfl⟩

def normalizedSums (S : J → Finset I) (d : J → ℝ) :
    EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J where
  toFun x := WithLp.toLp 2 fun j => (∑ i ∈ S j, x i) / d j
  map_add' x y := by
    apply PiLp.ext
    intro j
    simp only [PiLp.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' c x := by
    apply PiLp.ext
    intro j
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← Finset.mul_sum, mul_div_assoc]

def blockProjection (π : I → J) : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I :=
  normalizedSums (fun i => blockFiber π (π i)) (fun i => (blockFiber π (π i)).card)

theorem blockProjection_apply (π : I → J) (x : EuclideanSpace ℝ I) (i : I) :
    blockProjection π x i =
      (∑ k ∈ blockFiber π (π i), x k) / (blockFiber π (π i)).card := rfl

theorem blockProjection_mem_Icc (π : I → J) {x : EuclideanSpace ℝ I} {a b : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (i : I) : blockProjection π x i ∈ Set.Icc a b := by
  rw [blockProjection_apply, ← Finset.expect_eq_sum_div_card]
  exact ⟨Finset.le_expect (blockFiber_nonempty π i) (fun k _ => (hx k).1),
    Finset.expect_le (blockFiber_nonempty π i) (fun k _ => (hx k).2)⟩

theorem blockProjection_nested {π : I → J} {π₀ : I → J₀}
    (hn : ∀ i k, π i = π k → π₀ i = π₀ k) (x : EuclideanSpace ℝ I) :
    blockProjection π (blockProjection π₀ x) = blockProjection π₀ x := by
  apply PiLp.ext
  intro i
  have hc (k : I) (hk : k ∈ blockFiber π (π i)) :
      blockProjection π₀ x k = blockProjection π₀ x i := by
    rw [blockProjection_apply, blockProjection_apply, hn k i (mem_blockFiber.mp hk)]
  have hpos : 0 < ((blockFiber π (π i)).card : ℝ) :=
    Nat.cast_pos.mpr (blockFiber_nonempty π i).card_pos
  rw [blockProjection_apply, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpos.ne']

def blockCoordinates (π : I → J) : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J :=
  normalizedSums (blockFiber π) (fun j => Real.sqrt (blockFiber π j).card)

theorem blockCoordinates_apply (π : I → J) (x : EuclideanSpace ℝ I) (j : J) :
    blockCoordinates π x j = (∑ i ∈ blockFiber π j, x i) / Real.sqrt (blockFiber π j).card := rfl

variable [Fintype J]

theorem inner_blockProjection (π : I → J) (x y : EuclideanSpace ℝ I) :
    ⟪blockProjection π x, y⟫_ℝ = ⟪blockCoordinates π x, blockCoordinates π y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [blockCoordinates_apply, blockCoordinates_apply, div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _), mul_div_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [blockProjection_apply, (Finset.mem_filter.mp hi).2]

theorem isProjection_blockProjection (π : I → J) : IsProjection (blockProjection π) := by
  refine ⟨?_, blockProjection_nested (fun _ _ h => h)⟩
  intro x y
  rw [inner_blockProjection, real_inner_comm (blockProjection π y), inner_blockProjection,
    real_inner_comm]

theorem norm_blockProjection (π : I → J) (x : EuclideanSpace ℝ I) :
    ‖blockProjection π x‖ = ‖blockCoordinates π x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← (isProjection_blockProjection π).inner_left, inner_blockProjection,
    real_inner_self_eq_norm_sq]

theorem dist_blockProjection (π : I → J) (x y : EuclideanSpace ℝ I) :
    dist (blockProjection π x) (blockProjection π y) =
      dist (blockCoordinates π x) (blockCoordinates π y) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, norm_blockProjection]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
