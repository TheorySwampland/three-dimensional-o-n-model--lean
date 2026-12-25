module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The square norm of a symmetrized tensor power of a symmetric table with two or
three slots and a small operator norm, non-gaussianity/slow/stitch.md (8). The
constant is 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

open Tensor

variable {ι V : Type} [DecidableEq ι] [Fintype ι] [Fintype V]

/-- A table which does not depend on the order of its slots. -/
def IsSymmetric {ι V : Type} (A : (ι → V) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm ι) (x : ι → V), A (fun i => x (π i)) = A x

/-- The square norm is an operator bound. -/
theorem opBound_square (a : ι) (A : (ι → V) → ℝ) : OpBound a A (square A) := by
  intro u t
  have h1 : (∑ v, ∑ y, slot a A v y * u v * t y) ^ 2 ≤
      (∑ x, A x ^ 2) * ((∑ v, u v ^ 2) * ∑ y, t y ^ 2) := by
    rw [← sum_slot a A (· ^ 2), ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      sum_mul_sum, ← Fintype.sum_prod_type']
    simp_rw [mul_assoc, ← mul_pow]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [square, ← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _),
    ← Real.sqrt_mul (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _)), mul_assoc]
  exact Real.abs_le_sqrt h1

/-- The operator bound of a symmetric table does not depend on the slot. -/
theorem OpBound.of_symmetric {A : (ι → V) → ℝ} (hs : IsSymmetric A) {δ : ℝ} {a : ι}
    (h : OpBound a A δ) (b : ι) : OpBound b A δ := by
  intro u t
  let e : {i // i ≠ a} ≃ {i // i ≠ b} := (Equiv.swap a b).subtypeEquiv fun i => by
    rw [ne_eq, ne_eq, not_iff_not, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  let E : ({i // i ≠ b} → V) ≃ ({i // i ≠ a} → V) := Equiv.arrowCongr e.symm (Equiv.refl V)
  have k (v : V) (y : {i // i ≠ b} → V) : slot a A v (E y) = slot b A v y := by
    refine (congrArg A ?_).trans (hs (Equiv.swap a b) _)
    ext i
    by_cases c : i = a
    · subst c; simp
    · have d : Equiv.swap a b i ≠ b := fun d => c ((Equiv.swap a b).injective (by simpa using d))
      simp only [c, d, dite_false]
      rfl
  have := h u fun y => t (E.symm y)
  rw [E.symm.sum_comp fun y => t y ^ 2] at this
  refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun v _ => ?_))) this
  rw [← E.sum_comp]
  exact sum_congr rfl fun y _ => by rw [k, E.symm_apply_apply]

variable [DecidableEq V]

/-- The symmetrized tensor power with at most three slots per factor. For one
slot the operator hypothesis is not needed. -/
theorem symmetric_power_le {r : ℕ} (hr : 1 ≤ r) (hr3 : r ≤ 3) {l : ℕ} (hl : 1 ≤ l)
    {A : (Fin r → V) → ℝ} (hs : IsSymmetric A) {M : ℝ} (hA : square A ≤ M) (a : Fin r)
    (op : 2 ≤ r → OpBound a A (M * (l:ℝ) ^ (-100 : ℝ))) :
    square (symmetrize (power (I := Fin l) A)) ≤
      2 ^ l * M ^ l / ((l.factorial : ℝ)) ^ (((r:ℝ) - 1) / 2) := by
  have hM : 0 ≤ M := (square_nonneg A).trans hA
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have key : square (symmetrize (power (I := Fin l) A)) ^ 2 ≤
      (2 * M ^ 2) ^ l / (l.factorial : ℝ) ^ (r - 1) := by
    rcases hr.eq_or_lt with rfl | h2
    · have := symmetrize_power_sq_le (I := Fin l) (by simp) hM hM hA
        (fun b u t => (opBound_square b A u t).trans (by gcongr)) a
      simp only [Fintype.card_fin, Nat.sub_self, pow_zero, one_mul] at this ⊢
      exact this.trans (le_of_eq (by ring))
    · have := symmetrize_power_sq_le (I := Fin l) (by simpa using hr3) hM (by positivity) hA
        (fun b => (op h2).of_symmetric hs b) a
      simp only [Fintype.card_fin] at this
      refine this.trans ?_
      gcongr
      have small : (l:ℝ) ^ (r - 1) * (l:ℝ) ^ (-100 : ℝ) ≤ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
        refine Real.rpow_le_one_of_one_le_of_nonpos l1 ?_
        have : ((r - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : r - 1 ≤ 2)
        linarith
      nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg M)]
  have f0 : (0:ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  refine key.trans ?_
  have e : ((l.factorial : ℝ) ^ (((r:ℝ) - 1) / 2)) ^ 2 = (l.factorial : ℝ) ^ (r - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul f0.le, ← Real.rpow_natCast]
    congr 1; push_cast [Nat.cast_sub hr]; ring
  rw [div_pow, e]
  gcongr
  calc (2 * M ^ 2) ^ l = 2 ^ l * (M ^ l) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
    _ ≤ (2 ^ l) ^ 2 * (M ^ l) ^ 2 := by
      gcongr; exact le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero
    _ = _ := (mul_pow _ _ _).symm

/-- non-gaussianity/slow/stitch.md (8). -/
theorem symmetric_power : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, r = 2 ∨ r = 3 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (l : ℕ), 1 ≤ l → ∀ A : (Fin r → V) → ℝ,
      IsSymmetric A → ∀ M : ℝ, square A ≤ M → ∀ a, OpBound a A (M * (l:ℝ) ^ (-100 : ℝ)) →
        square (symmetrize (power (I := Fin l) A)) ≤
          C ^ l * M ^ l / (l.factorial : ℝ) ^ (((r:ℝ) - 1) / 2) :=
  ⟨2, two_pos, fun r hr V _ _ l hl A hs M hA a op =>
    symmetric_power_le (by omega) (by omega) hl hs hA a fun _ => op⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
