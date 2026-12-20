module

public import ONModel3D.StatisticalMechanics.LeeYang.SphereHaar
public import ONModel3D.StatisticalMechanics.LeeYang.Polarization
import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AngularDerivative
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Ring

/-! The full-sphere moment recurrence for a complex-valued real-linear
form, continuity/cone-source.md, lines 48–55. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory PhaseDiagram PhaseDiagram.Length
open scoped InnerProductSpace

variable {N : ℕ+}

private theorem pole_pair (F : SpinSpace N →ₗ[ℝ] ℂ) (n : ℕ) {i j : Fin N} (hij : i ≠ j) :
    ((n : ℂ) + 1) * (∫ g : SpinGroup N, F (spinAction g (pole i))^n *
        F (spinAction g (pole j))^2 ∂(uniformGroup N).toMeasure) =
      ∫ g : SpinGroup N, F (spinAction g (pole i))^(n+2) ∂(uniformGroup N).toMeasure := by
  have hc (k : Fin N) : Continuous (fun g : SpinGroup N => F (spinAction g (pole k))) :=
    F.continuous_of_finiteDimensional.comp ((continuous_spinAction_apply N).comp
      (continuous_id'.prodMk continuous_const))
  refine angular_moment_recurrence (uniformGroup N).toMeasure (hc i) (hc j) n fun t => ?_
  let v := Real.cos t • pole i + Real.sin t • pole j
  have hn : ‖pole i‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pole]
    unfold v
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_pole,
      pole_apply, ite_eq_right hij]
    simp only [norm_smul, norm_pole, Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero, one_pow]
    rw [add_comm, Real.sin_sq_add_cos_sq]
  let U := (ℝ ∙ (pole i - v))ᗮ.reflection
  have hU : U (pole i) = v := Submodule.reflection_sub hn
  simpa only [hU, v, map_add, map_smul, Complex.real_smul] using
    integral_spinAction_apply (fun x => F x ^ (n+2)) U (pole i)

theorem sphereMoment_step (F : SpinSpace N →ₗ[ℝ] ℂ) (n : ℕ) :
    ((N.val : ℂ) + n) * (∫ σ : Spin N, F σ.val^(n+2) ∂sphereLaw N) =
      ((n : ℂ) + 1) * (∑ k : Fin N, F (pole k)^2) *
        (∫ σ : Spin N, F σ.val^n ∂sphereLaw N) := by
  let i : Fin N := ⟨0, N.pos⟩
  let X (k : Fin N) (g : SpinGroup N) := F (spinAction g (pole k))
  let M (m : ℕ) := ∫ g, X i g ^ m ∂(uniformGroup N).toMeasure
  let A (k : Fin N) := ((n : ℂ) + 1) *
    ∫ g, X i g ^ n * X k g ^ 2 ∂(uniformGroup N).toMeasure
  have hM (m : ℕ) : M m = ∫ σ : Spin N, F σ.val ^ m ∂sphereLaw N :=
    integral_spinAction_pole (fun x => F x ^ m) (F.continuous_of_finiteDimensional.pow m) i
  have hsum : (∑ k, A k) = ((n : ℂ) + 1) * (∑ k, F (pole k)^2) * M n := by
    have hc (k : Fin N) : Continuous (X k) :=
      F.continuous_of_finiteDimensional.comp ((continuous_spinAction_apply N).comp
        (continuous_id'.prodMk continuous_const))
    have ht (g : SpinGroup N) : (∑ k, X k g ^ 2) = ∑ k, F (pole k)^2 :=
      sum_form_sq F (spinAction g)
    unfold A
    rw [← Finset.mul_sum, ← integral_finsetSum _ (f := fun k g => X i g ^ n * X k g ^ 2)
      (fun k _ => (((hc i).pow n).mul ((hc k).pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _))]
    simp only [← Finset.mul_sum, ht, integral_mul_const, M]
    ring
  have hdiag : A i = ((n : ℂ) + 1) * M (n+2) := by simp only [A, M, ← pow_add]
  let S := Finset.univ.erase i
  have hS : (∑ k ∈ S, A k) = (S.card : ℂ) * M (n+2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun k hk => pole_pair F n (Finset.mem_erase.mp hk).1.symm
  have hcard : (S.card : ℂ) + 1 = (N.val : ℂ) := by
    have h : S.card + 1 = N.val := by
      unfold S
      rw [Finset.card_erase_add_one (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    exact_mod_cast h
  rw [← hM, ← hM, ← hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hS, hdiag, ← hcard]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
