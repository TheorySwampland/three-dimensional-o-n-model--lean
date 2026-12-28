module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Cubic
public import Mathlib.GroupTheory.Perm.Sign

/-! # Generation of the signed permutation matrices by lattice mirrors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

open Critical.Interaction (radius)

/-- The matrices obtained from the allowed face and coordinate mirrors. -/
inductive Generated : Tensor → Prop
  | one : Generated 1
  | mirror {a : Space} (h : CubicNormal a) : Generated (reflection a.ofLp)
  | mul {U V : Tensor} : Generated U → Generated V → Generated (U * V)

private theorem unit_entry (a : Space) (ha : ‖a‖ = 1) (i j : Fin 3) :
    reflection a.ofLp i j = (if i = j then 1 else 0) - 2 * (a i * a j) := by
  have hr : radius a.ofLp = 1 := by simpa [radius, EuclideanSpace.norm_eq] using ha
  simp [reflection, hr, Matrix.one_apply, Matrix.vecMulVec_apply]

theorem basis_entry (i k l : Fin 3) : reflection (basis i).ofLp k l =
    if k = l then (if k = i then -1 else 1) else 0 := by
  rw [unit_entry _ (basis_unit _)]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      norm_num [basis, PiLp.single_apply]
    · simp [basis, hl, Ne.symm hl]
  · simp [basis, PiLp.single_apply, hk]

private theorem minus_unit {i j : Fin 3} (hij : i ≠ j) :
    ‖diagonal i j (-1)‖ = 1 := by
  have h : ‖basis i - basis j‖ = Real.sqrt 2 := by
    have hsq : ‖basis i - basis j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, basis_unit, basis_unit, basis_inner]
      norm_num [hij]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [diagonal, neg_one_smul, ← sub_eq_add_neg, norm_smul, h, Real.norm_eq_abs,
    abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity)]

theorem swap_matrix {i j : Fin 3} (hij : i ≠ j) :
    reflection (diagonal i j (-1)).ofLp = cubeMatrix (Equiv.swap i j) (fun _ => true) := by
  ext k l
  rw [unit_entry _ (minus_unit hij)]
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2:ℝ) := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      norm_num [cubeMatrix, direction, diagonal, basis, PiLp.single_apply, hij, Ne.symm hij, hr]
    · by_cases hm : l = j
      · subst l
        norm_num [cubeMatrix, direction, diagonal, basis, PiLp.single_apply, hij, Ne.symm hij, hr]
      · simp [cubeMatrix, diagonal, basis, hij, hl, hm, Ne.symm hl, Ne.symm hm]
  · by_cases hk' : k = j
    · subst k
      by_cases hl : l = i
      · subst l
        norm_num [cubeMatrix, direction, diagonal, basis, PiLp.single_apply, hij, Ne.symm hij, hr]
      · by_cases hm : l = j
        · subst l
          norm_num [cubeMatrix, direction, diagonal, basis, PiLp.single_apply, hij, Ne.symm hij, hr]
        · simp [cubeMatrix, diagonal, basis, hij, hl, hm, Ne.symm hl, Ne.symm hm]
    · simp [cubeMatrix, direction, diagonal, basis, PiLp.single_apply, hk, hk',
        Equiv.swap_apply_of_ne_of_ne hk hk']

theorem cube_right (π ρ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    cubeMatrix π s * cubeMatrix ρ (fun _ => true) = cubeMatrix (ρ * π) s := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
  · simp [cubeMatrix, direction, mul_ite, Equiv.Perm.mul_apply]
  · intro k _ hk
    simp [cubeMatrix, Ne.symm hk]
  · simp

theorem Generated.perm (π : Equiv.Perm (Fin 3)) :
    Generated (cubeMatrix π (fun _ => true)) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    rw [show cubeMatrix 1 (fun _ => true) = 1 by
      ext i j; simp [cubeMatrix, direction, Matrix.one_apply]]
    exact .one
  | swap_mul π i j hij ih =>
    rw [← cube_right, ← swap_matrix hij]
    exact ih.mul (.mirror (.face i j hij (-1) (.inr rfl)))

private def mask (I : Finset (Fin 3)) (k : Fin 3) := decide (k ∉ I)

private theorem signs (π : Equiv.Perm (Fin 3)) (I : Finset (Fin 3)) :
    Generated (cubeMatrix π (mask I)) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [show mask ∅ = fun _ => true by funext i; simp [mask]]
    exact Generated.perm π
  | @insert i I hi ih =>
    have he : reflection (basis i).ofLp * cubeMatrix π (mask I) =
        cubeMatrix π (mask (insert i I)) := by
      ext k l
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · by_cases hk : k = i
        · subst k
          simp [basis_entry, cubeMatrix, mask, direction, hi]
        · simp [basis_entry, cubeMatrix, mask, hk]
      · intro j _ hj
        rw [basis_entry, ite_eq_right (Ne.symm hj), zero_mul]
      · simp
    rw [← he]
    exact (Generated.mirror (.axis i)).mul ih

theorem cube_generated (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    Generated (cubeMatrix π s) := by
  let I := Finset.univ.filter (fun i => s i = false)
  have h : mask I = s := by
    funext i
    cases hi : s i <;> simp [mask, I, hi]
  rw [← h]
  exact signs π I

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
