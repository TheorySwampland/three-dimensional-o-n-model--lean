module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Action
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Gram

/-! Estimating a projected slot by the corresponding operator bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Partition

namespace Action

variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    {L : V → V → ℝ} {c : ℝ}

theorem slot_change (L : V → V → ℝ) (a : J) (F : (J → V) → ℝ)
    (x : V) (u : {i // i ≠ a} → V) :
    Tensor.slot a (act (changeAt L a) F) x u =
      ∑ y, Tensor.slot a F y u * L x y := by
  rw [Tensor.slot, act, ← (Equiv.funSplitAt a V).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single_of_mem u (mem_univ u)]
  · rw [prod_eq_single_of_mem a (mem_univ a)]
    · simp only [changeAt, Equiv.funSplitAt_symm_apply, dite_true, ite_true]
      rw [mul_comm]
      refine congrArg (· * L x y) (congrArg F (funext fun i => ?_))
      rw [Equiv.funSplitAt_symm_apply]
    · intro i _ hi
      simp [changeAt, hi, eye]
  · intro v _ hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    rw [prod_eq_zero (mem_univ i.val), zero_mul]
    simp only [changeAt, ite_eq_right i.property, Equiv.funSplitAt_symm_apply,
      dite_eq_right i.property, eye]
    exact ite_eq_right hi.symm

theorem change_size_sq (L : V → V → ℝ) (a : J) (F : (J → V) → ℝ) :
    size (act (changeAt L a) F)^2 =
      ∑ x, ∑ u, (∑ y, Tensor.slot a F y u * L x y)^2 := by
  rw [size_sq, ← Table.Symmetric.sum_slot a _ (fun x => x^2)]
  simp only [slot_change]

theorem change_size (L : V → V → ℝ) {a : J} {F : (J → V) → ℝ}
    (h : Bound (Tensor.slot a F) c) :
    size (act (changeAt L a) F) ≤ c * Real.sqrt (∑ x, ∑ y, L x y ^ 2) := by
  refine (sq_le_sq₀ (size_nonneg _) (mul_nonneg h.1 (Real.sqrt_nonneg _))).mp ?_
  rw [change_size_sq, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _), mul_sum]
  refine sum_le_sum ?_
  intro x _
  have ht := pow_le_pow_left₀ (size_nonneg _) (h.image (L x)) 2
  rw [size_sq, mul_pow, size_sq] at ht
  exact ht

end Action

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
