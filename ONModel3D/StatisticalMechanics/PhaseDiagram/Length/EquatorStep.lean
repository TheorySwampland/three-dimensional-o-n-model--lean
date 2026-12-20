module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Equator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AngularDerivative

/-! The harmonic recurrence in embedding/charge-axis.md, line 59.
Rotate the sampled pole towards each other transverse coordinate,
then sum the second derivatives using the vanishing sum of squares. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (planeRotation planeRotation_first planeRotation_second)
open QuantumFieldTheory.SpinField.Critical.AngularCharge (planeRotation_other)

variable {N : ℕ+} {i j k a b : Fin N}

private theorem equator_pair (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (F : SpinSpace N →ₗ[ℝ] ℂ) (n : ℕ) :
    ((n:ℂ) + 1) * (∫ g : ↥(fixGroup i), (F (spinAction g.val (pole j)))^n *
      (F (spinAction g.val (pole k)))^2 ∂(uniformFix i).toMeasure) =
        equatorMoment i j F (n+2) := by
  refine angular_moment_recurrence (uniformFix i).toMeasure
    (continuous_equator i j F) (continuous_equator i k F) n fun t => ?_
  have hi : planeRotation hkj t (pole i) = pole i := by
    ext r
    by_cases hr : r = k
    · subst r
      simp [planeRotation_first,pole_apply,hki,hij.symm]
    by_cases hr' : r = j
    · subst r
      simp [planeRotation_second,pole_apply,hki,hij.symm]
    exact planeRotation_other hkj t _ hr hr'
  have hj : planeRotation hkj t (pole j) = Real.cos t • pole j + Real.sin t • pole k := by
    ext r
    by_cases hr : r = k
    · subst r
      simp [planeRotation_first,pole_apply,hkj]
    by_cases hr' : r = j
    · subst r
      simp [planeRotation_second,pole_apply,hkj,hkj.symm]
    simp [planeRotation_other hkj t _ hr hr',pole_apply,hr,hr']
  have h := integral_fixAction_apply i (fun x => (F x)^(n+2))
    (planeRotation hkj t) hi (pole j)
  simpa only [hj,map_add,map_smul,Complex.real_smul] using h

theorem equatorMoment_step (hij : i ≠ j) (hab : a ≠ b)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (n : ℕ) :
    let F := circleForm a b U
    ((N.val:ℂ) + n - 1) * equatorMoment i j F (n+2) =
      -((n:ℂ) + 1) * (F (pole i))^2 * equatorMoment i j F n := by
  intro F
  let X (k : Fin N) (g : ↥(fixGroup i)) := F (spinAction g.val (pole k))
  let M (k : Fin N) := ((n:ℂ) + 1) * ∫ g, (X j g)^n * (X k g)^2 ∂(uniformFix i).toMeasure
  have hs : (∑ k, M k) = 0 := by
    have hc (k : Fin N) : Continuous (X k) := continuous_equator i k F
    have ht (g : ↥(fixGroup i)) : (∑ k, (X k g)^2) = 0 :=
      sum_circleForm_sq_map hab U (spinAction g.val)
    unfold M
    rw [← Finset.mul_sum,← integral_finsetSum _ (f := fun k g => (X j g)^n * (X k g)^2)
      (fun k _ => (((hc j).pow n).mul ((hc k).pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _))]
    simp only [← Finset.mul_sum,ht,mul_zero,integral_zero]
  have hi : M i = ((n:ℂ) + 1) * (equatorMoment i j F n * (F (pole i))^2) := by
    have he (g : ↥(fixGroup i)) : X i g = F (pole i) := congrArg F (spinAction_fix g)
    simp only [M,he,integral_mul_const]
    rfl
  have hj : M j = ((n:ℂ) + 1) * equatorMoment i j F (n+2) := by
    simp only [M,← pow_add]
    rfl
  let S := (Finset.univ.erase i).erase j
  have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hS : (∑ k ∈ S, M k) = (S.card:ℂ) * equatorMoment i j F (n+2) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkj,hki⟩ := Finset.mem_erase.mp hk
    exact equator_pair hij (Finset.mem_erase.mp hki).1 hkj F n
  have hcard : (S.card:ℂ) + 1 + 1 = (N.val:ℂ) := by
    have he : S.card + 1 + 1 = N.val := by
      unfold S
      rw [Finset.card_erase_add_one hji,
        Finset.card_erase_add_one (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    exact_mod_cast he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ hji,hS,hi,hj] at hs
  rw [← hcard]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ hs
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
