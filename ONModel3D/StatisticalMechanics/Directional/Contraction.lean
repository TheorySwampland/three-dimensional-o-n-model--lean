module

public import ONModel3D.Definition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Contract the second and fourth coordinate moment identities against
a unit test vector, ising-ii/random.md, lines 36–58, equation (4). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open scoped InnerProductSpace
variable {N : ℕ+} {ι : Type} [Fintype ι]

private theorem inner_square (c : ℝ) (s t : Spin N) :
    (∑ i, ∑ j, c * s.val i * s.val j * t.val i * t.val j) = c * ⟪s.val,t.val⟫_ℝ ^ 2 := by
  rw [PiLp.inner_apply, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Real.inner_apply]
  ring

private theorem unit_contraction (t : Spin N) :
    (∑ i, ∑ j, (if i = j then (1:ℝ) else 0) * t.val i * t.val j) = 1 := by
  have h := real_inner_self_eq_norm_sq t.val
  rw [norm_eq_of_mem_sphere t, one_pow, PiLp.inner_apply] at h
  simpa [ite_mul, Real.inner_apply, sq] using h

private theorem contract_sum (p : ι → ℝ) (e : ι → Spin N) (t : Spin N) :
    (∑ a, p a * ⟪(e a).val,t.val⟫_ℝ ^ 2) =
      ∑ i, ∑ j, (∑ a, p a * (e a).val i * (e a).val j) * t.val i * t.val j := by
  simp only [← inner_square, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem contract_fourth (p : ι → ℝ) (e : ι → Spin N) (s t : Spin N)
    (h : ∀ i j : Fin N, (∑ a, p a * ⟪(e a).val,s.val⟫_ℝ ^ 2 * (e a).val i * (e a).val j) =
      ((if i = j then 1 else 0) + 2*s.val i*s.val j) / ((N.val:ℝ)*(N.val+2))) :
    (∑ a, p a * ⟪(e a).val,s.val⟫_ℝ ^ 2 * ⟪(e a).val,t.val⟫_ℝ ^ 2) =
      (1 + 2*⟪s.val,t.val⟫_ℝ ^ 2) / ((N.val:ℝ)*(N.val+2)) := by
  rw [contract_sum (fun a => p a * ⟪(e a).val,s.val⟫_ℝ ^ 2) e t]
  simp only [h, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib,
    unit_contraction, inner_square]

theorem contract_second (p : ι → ℝ) (e : ι → Spin N) (t : Spin N)
    (h : ∀ i j : Fin N, (∑ a, p a * (e a).val i * (e a).val j) =
      (if i = j then 1 else 0) / (N.val:ℝ)) :
    (∑ a, p a * ⟪(e a).val,t.val⟫_ℝ ^ 2) = 1 / (N.val:ℝ) := by
  rw [contract_sum p e t]
  simp only [h, div_mul_eq_mul_div, ← Finset.sum_div, unit_contraction]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
