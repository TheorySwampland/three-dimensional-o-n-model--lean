module

public import UniqueCFT.Entropy.Mutual.Limit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Dominate a joint density by a product at a price depending only on the fixed inner dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open UniqueCFT.Entropy UniqueCFT.Entropy.Mutual Matrix
open scoped Kronecker MatrixOrder

namespace Exterior

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℝ}

private def shift (B : Type*) [DecidableEq B] (i j : A) :
    Matrix (A × B) (A × B) ℝ :=
  .of fun x y => if y.1 = j then if x = (i, y.2) then 1 else 0 else 0

private theorem shift_apply (ρ : Matrix (A × B) (A × B) ℝ) (i j : A) (x y : A × B) :
    ((shift B i j)ᵀ * ρ * shift B i j) x y =
      if x.1 = j then if y.1 = j then ρ (i, x.2) (i, y.2) else 0 else 0 := by
  by_cases hx : x.1 = j <;> by_cases hy : y.1 = j <;>
    simp [Matrix.mul_apply, shift, hx, hy, ite_mul, mul_ite]

private theorem identity_sum (A B : Type*) [Fintype A] [DecidableEq A] [DecidableEq B] :
    (∑ i : A, shift B i i) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Matrix.sum_apply, shift, Matrix.one_apply]

private theorem trace_sum (ρ : Matrix (A × B) (A × B) ℝ) :
    (1 : Matrix A A ℝ) ⊗ₖ traceLeft ρ =
      ∑ j : A, ∑ i : A, (shift B i j)ᴴ * ρ * shift B i j := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · by_cases h : c = a
    · subst c
      simp [Matrix.sum_apply, shift_apply, traceLeft_apply]
    simp [Matrix.sum_apply, shift_apply, Ne.symm h, h]
  · intro j _ hj
    simp [Matrix.sum_apply, shift_apply, Ne.symm hj]
  simp

private theorem block_bound (hp : ρ.PosSemidef) :
    (∑ i : A, (shift B i i)ᴴ * ρ * shift B i i) ≤ (1 : Matrix A A ℝ) ⊗ₖ traceLeft ρ := by
  rw [trace_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact Finset.single_le_sum (f := fun i => (shift B i j)ᴴ * ρ * shift B i j)
    (fun _ _ => (hp.conjTranspose_mul_mul_same _).nonneg) (Finset.mem_univ j)

private theorem diagonal_bound (hp : ρ.PosSemidef) :
    ρ ≤ (Fintype.card A : ℝ) • ∑ i : A, (shift B i i)ᴴ * ρ * shift B i i := by
  let P (i : A) := shift B i i
  let H (i j : A) := (P i)ᴴ * ρ * P j
  have hi (i j : A) : H i j + H j i ≤ H i i + H j j := by
    apply Matrix.le_iff.mpr
    have ht := hp.conjTranspose_mul_mul_same (P i - P j)
    rw [conjTranspose_sub, sub_mul, mul_sub, sub_mul, sub_mul] at ht
    convert ht using 1
    unfold H
    abel
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hi i j
  have hm : ∑ i, ∑ j, H i j = ρ := by
    simp only [H, ← Matrix.mul_sum, ← Matrix.sum_mul, ← conjTranspose_sum,
      P, identity_sum, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hm' : ∑ i, ∑ j, H j i = ρ := Finset.sum_comm.trans hm
  simp only [Finset.sum_add_distrib, hm, hm', Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum] at hsum
  rw [← two_smul ℝ, ← two_smul ℝ] at hsum
  have h := Mutual.smul_le hsum (by norm_num : (0:ℝ) ≤ 1/2)
  rw [smul_smul, smul_smul, one_div_mul_cancel two_ne_zero, one_smul, one_smul] at h
  exact h

theorem product_bound [Nonempty A] (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ProductBound ρ ((Fintype.card A : ℝ)^2) := by
  let d := (Fintype.card A : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨d⁻¹ • (1 : Matrix A A ℝ), traceLeft ρ, PosSemidef.one.smul (by positivity),
    ?_, traceLeft_posSemidef hp, (trace_traceLeft _).trans ht, ?_⟩
  · rw [trace_smul, trace_one, smul_eq_mul]
    exact inv_mul_cancel₀ hd.ne'
  change ρ ≤ d ^ 2 • _
  rw [smul_kronecker, smul_smul, sq, mul_inv_cancel_right₀ hd.ne']
  exact (diagonal_bound hp).trans (Mutual.smul_le (block_bound hp) hd.le)

end Exterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
