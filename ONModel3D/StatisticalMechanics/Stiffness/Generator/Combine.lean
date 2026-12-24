module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Reflect

/-! The responses of all pairs of skew generators follow from the diagonal
responses of the coordinate rotations, when the state is invariant under the
stabilizer of one coordinate axis. The coefficient is the inner product of the
two velocities of the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β ρ r : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

theorem neg_generator (T : SpinSpace N →L[ℝ] SpinSpace N) : (-1 : ℝ) • T = -T := by
  ext1 v
  rw [smul_apply, neg_apply, neg_one_smul]

theorem response_neg_left (h : HasResponse β ν T S r) : HasResponse β ν (-T) S (-r) := by
  simpa only [neg_generator, neg_one_mul] using response_smul_left (-1) h

theorem response_neg_right (h : HasResponse β ν T S r) : HasResponse β ν T (-S) (-r) := by
  simpa only [neg_generator, neg_one_mul] using response_smul_right (-1) h

theorem response_expand_left (hT : T.adjoint = -T) (v w : SpinSpace N)
    (h : ∀ p q, HasResponse β ν (basicRotation p q) S (ρ * ⟪basicRotation p q v, w⟫_ℝ)) :
    HasResponse β ν T S (ρ * ⟪T v, w⟫_ℝ) := by
  have hs := response_sum_left Finset.univ fun p _ => response_sum_left Finset.univ
    fun q _ => response_smul_left ((T (axis p)) q / 2) (h p q)
  rw [← skew_eq_half_sum hT] at hs
  convert hs using 1
  conv_lhs => rw [skew_eq_half_sum hT]
  simp only [sum_apply, smul_apply, sum_inner, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _

theorem response_expand_right (hS : S.adjoint = -S) (v w : SpinSpace N)
    (h : ∀ p q, HasResponse β ν T (basicRotation p q) (ρ * ⟪v, basicRotation p q w⟫_ℝ)) :
    HasResponse β ν T S (ρ * ⟪v, S w⟫_ℝ) := by
  have hs := response_sum_right Finset.univ fun p _ => response_sum_right Finset.univ
    fun q _ => response_smul_right ((S (axis p)) q / 2) (h p q)
  rw [← skew_eq_half_sum hS] at hs
  convert hs using 1
  conv_lhs => rw [skew_eq_half_sum hS]
  simp only [sum_apply, smul_apply, inner_sum, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _

/-- The same rotation in both slots. Its coefficient is `ρ` when the pair
contains the axis and zero otherwise. -/
theorem response_diagonal {e : Fin N}
    (h : ∀ q, q ≠ e → HasResponse β ν (basicRotation e q) (basicRotation e q) ρ)
    (h₀ : ∀ p q, p ≠ e → q ≠ e → p ≠ q →
      HasResponse β ν (basicRotation p q) (basicRotation p q) 0) {p q : Fin N} (hpq : p ≠ q) :
    HasResponse β ν (basicRotation p q) (basicRotation p q)
      (ρ * ⟪basicRotation p q (axis e), basicRotation p q (axis e)⟫_ℝ) := by
  have hu (q : Fin N) (hq : q ≠ e) :
      ⟪basicRotation e q (axis e), basicRotation e q (axis e)⟫_ℝ = 1 := by
    simp [basicRotation_apply, hq.symm]
  by_cases hp : p = e
  · subst p
    rw [hu q hpq.symm, mul_one]
    exact h q hpq.symm
  by_cases hq : q = e
  · subst q
    rw [basicRotation_swap e p, neg_apply, inner_neg_neg, hu p hp, mul_one]
    simpa only [neg_neg] using response_neg_left (response_neg_right (h p hp))
  · have hz : basicRotation p q (axis e) = 0 := by simp [basicRotation_apply, hp, hq]
    rw [hz, inner_zero_left, mul_zero]
    exact h₀ p q hp hq hpq

/-- Two arbitrary coordinate rotations. Reversing one transverse coordinate
removes the mixed twist of two different coordinate planes. -/
theorem response_basic {e : Fin N}
    (hν : ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U (axis e) = axis e → rotateLaw U ν = ν)
    (h : ∀ q, q ≠ e → HasResponse β ν (basicRotation e q) (basicRotation e q) ρ)
    (h₀ : ∀ p q, p ≠ e → q ≠ e → p ≠ q →
      HasResponse β ν (basicRotation p q) (basicRotation p q) 0) (p q p' q' : Fin N) :
    HasResponse β ν (basicRotation p q) (basicRotation p' q')
      (ρ * ⟪basicRotation p q (axis e), basicRotation p' q' (axis e)⟫_ℝ) := by
  by_cases hpq : p = q
  · subst q
    simpa [basicRotation_self] using response_of_twist_zero fun _ _ _ => twist_zero_left
  by_cases hpq' : p' = q'
  · subst q'
    simpa [basicRotation_self] using response_of_twist_zero fun _ _ _ => twist_zero_right
  by_cases hs : p = p' ∧ q = q'
  · obtain ⟨rfl, rfl⟩ := hs
    exact response_diagonal h h₀ hpq
  by_cases hw : p = q' ∧ q = p'
  · obtain ⟨rfl, rfl⟩ := hw
    rw [basicRotation_swap p q, neg_apply, inner_neg_right, mul_neg]
    exact response_neg_right (response_diagonal h h₀ hpq)
  obtain ⟨a, ha, hc⟩ := exists_flip e hpq hpq' hs hw
  rw [inner_flip_zero ha hc, mul_zero]
  exact response_of_twist_zero (twist_flip_zero (hν _ (flip_fix ha)) hc)

/-- All skew generators, from the diagonal responses of coordinate rotations. -/
theorem response_combine {e : Fin N}
    (hν : ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U (axis e) = axis e → rotateLaw U ν = ν)
    (h : ∀ q, q ≠ e → HasResponse β ν (basicRotation e q) (basicRotation e q) ρ)
    (h₀ : ∀ p q, p ≠ e → q ≠ e → p ≠ q →
      HasResponse β ν (basicRotation p q) (basicRotation p q) 0)
    (hT : T.adjoint = -T) (hS : S.adjoint = -S) :
    HasResponse β ν T S (ρ * ⟪T (axis e), S (axis e)⟫_ℝ) :=
  response_expand_right hS _ _ fun p' q' => response_expand_left hT _ _ fun p q =>
    response_basic hν h h₀ p q p' q'

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator
end
