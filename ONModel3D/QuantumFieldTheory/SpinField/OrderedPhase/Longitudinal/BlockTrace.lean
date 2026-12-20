module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockProjection
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! Block dimensions in longitudinal-zero/block.md (2), lines 24–34,
and the normalized coordinates in longitudinal-zero/sparse.md, line 83.
Each occupied block contributes one to the trace, and an empty block contributes zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open scoped InnerProductSpace

variable {I J L : Type*} [Fintype I] {π : I → J}

theorem trace_blockProjection_le [Fintype J] (π : I → J) :
    LinearMap.trace ℝ (EuclideanSpace ℝ I) (blockProjection π) ≤ (Fintype.card J : ℝ) := by
  classical
  let b := EuclideanSpace.basisFun I ℝ
  have he (i : I) :
      ⟪b i, blockProjection π (b i)⟫_ℝ = ((blockFiber π (π i)).card : ℝ)⁻¹ := by
    rw [show b i = _ from EuclideanSpace.basisFun_apply I ℝ i,
      EuclideanSpace.inner_single_left, map_one, one_mul, blockProjection_apply,
      Finset.sum_eq_single_of_mem i (mem_blockFiber.mpr rfl)]
    · simp
    · exact fun k _ hki => PiLp.single_eq_of_ne _ hki _
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [he]
  rw [← Finset.sum_fiberwise' Finset.univ π (fun j => ((blockFiber π j).card : ℝ)⁻¹)]
  calc
    _ ≤ ∑ _j : J, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change (∑ _i ∈ blockFiber π j, ((blockFiber π j).card : ℝ)⁻¹) ≤ 1
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_le_one
    _ = _ := by simp

theorem blockProjection_self (hπ : Function.Injective π) : blockProjection π = 1 := by
  classical
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  have hf : blockFiber π (π i) = {i} := by
    ext k
    rw [mem_blockFiber, hπ.eq_iff, Finset.mem_singleton]
  rw [blockProjection_apply, hf, Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, div_one, one_apply_eq_self]

variable [Fintype L]

private def blockEmbedding (e : I ≃ J × L) (j : J) : L ↪ I :=
  ⟨fun k => e.symm (j, k), fun _ _ h => congrArg Prod.snd (e.symm.injective h)⟩

private theorem blockFiber_equiv (e : I ≃ J × L) (he : ∀ i, (e i).1 = π i) (j : J) :
    blockFiber π j = Finset.univ.map (blockEmbedding e j) := by
  ext i
  rw [mem_blockFiber, ← he, Finset.mem_map]
  constructor
  · intro h
    refine ⟨(e i).2, Finset.mem_univ _, ?_⟩
    change e.symm (j, (e i).2) = i
    rw [← h, Prod.mk.eta, e.symm_apply_apply]
  · rintro ⟨k, _, rfl⟩
    change (e (e.symm (j, k))).1 = j
    rw [e.apply_symm_apply]

theorem blockFiber_card_equiv (e : I ≃ J × L) (he : ∀ i, (e i).1 = π i) (j : J) :
    (blockFiber π j).card = Fintype.card L := by
  rw [blockFiber_equiv e he, Finset.card_map, Finset.card_univ]

theorem sum_blockFiber_equiv (e : I ≃ J × L) (he : ∀ i, (e i).1 = π i)
    (x : EuclideanSpace ℝ I) (j : J) :
    (∑ i ∈ blockFiber π j, x i) = ∑ k, x (e.symm (j, k)) := by
  rw [blockFiber_equiv e he, Finset.sum_map]
  rfl

theorem blockProjection_equiv_apply (e : I ≃ J × L) (he : ∀ i, (e i).1 = π i)
    (x : EuclideanSpace ℝ I) (j : J) (k : L) :
    blockProjection π x (e.symm (j, k)) = (Fintype.card L : ℝ)⁻¹ * ∑ k', x (e.symm (j, k')) := by
  rw [blockProjection_apply, ← he, e.apply_symm_apply, sum_blockFiber_equiv e he,
    blockFiber_card_equiv e he, div_eq_inv_mul]

theorem blockCoordinates_equiv_apply (e : I ≃ J × L) (he : ∀ i, (e i).1 = π i)
    (x : EuclideanSpace ℝ I) (j : J) :
    blockCoordinates π x j = (∑ k, x (e.symm (j, k))) / Real.sqrt (Fintype.card L) := by
  rw [blockCoordinates_apply, sum_blockFiber_equiv e he, blockFiber_card_equiv e he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
