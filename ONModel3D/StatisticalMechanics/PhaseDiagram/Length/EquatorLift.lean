module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Equator

/-! A binomial expansion reconstructs each latitude moment from the
value at the pole and the equatorial moments. No division by the polar
value or the scaling factor is required. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory

variable {N : ℕ+} {i j : Fin N}

theorem integral_power_latitude (i j : Fin N) (F : SpinSpace N →ₗ[ℝ] ℂ) (l : ℕ) (t : ℝ) :
    (∫ g : ↥(fixGroup i), (F (spinAction g.val (latitude i j t)))^l ∂(uniformFix i).toMeasure) =
      ∑ n ∈ Finset.range (l+1), (Real.sqrt (1-t^2) : ℂ)^n * ((t : ℂ) * F (pole i))^(l-n) *
        (l.choose n : ℂ) * equatorMoment i j F n := by
  let c (n : ℕ) := (Real.sqrt (1-t^2) : ℂ)^n * ((t : ℂ) * F (pole i))^(l-n) * (l.choose n : ℂ)
  have h (g : ↥(fixGroup i)) : (F (spinAction g.val (latitude i j t)))^l =
      ∑ n ∈ Finset.range (l+1), c n * (F (spinAction g.val (pole j)))^n := by
    have hfix : spinAction g.val (pole i) = pole i := spinAction_fix g
    rw [latitude, map_add, map_smul, map_smul, hfix, map_add, map_smul, map_smul,
      Complex.real_smul, Complex.real_smul, add_comm, add_pow]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_pow]
    unfold c
    ac_rfl
  have hi (n : ℕ) : Integrable (fun g : ↥(fixGroup i) => (F (spinAction g.val (pole j)))^n)
      (uniformFix i).toMeasure :=
    ((continuous_equator i j F).pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [h]
  rw [integral_finsetSum _ (fun n _ => (hi n).const_mul (c n))]
  simp only [integral_const_mul, c, equatorMoment]

theorem integral_power_of_equator (hij : i ≠ j) {F G : SpinSpace N →ₗ[ℝ] ℂ} {z : ℂ}
    (hp : F (pole i) = z * G (pole i))
    (he : ∀ n : ℕ, equatorMoment i j F n = z^n * equatorMoment i j G n)
    (l : ℕ) (s : Spin N) :
    (∫ g : ↥(fixGroup i), (F (spinAction g.val s.val))^l ∂(uniformFix i).toMeasure) =
      z^l * ∫ g : ↥(fixGroup i), (G (spinAction g.val s.val))^l ∂(uniformFix i).toMeasure := by
  obtain ⟨U, hu, hs⟩ := exists_fix_latitude hij s
  rw [← hs, integral_fixAction_apply i (fun x => (F x)^l) U hu,
    integral_fixAction_apply i (fun x => (G x)^l) U hu,
    integral_power_latitude, integral_power_latitude, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hz : z^l = z^(l-n) * z^n := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  rw [hp, he n, mul_left_comm _ z (G (pole i)), mul_pow z, hz]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
