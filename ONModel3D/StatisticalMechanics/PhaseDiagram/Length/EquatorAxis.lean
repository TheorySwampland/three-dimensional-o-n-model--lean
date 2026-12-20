module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Equator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The standard circle form on the axis in embedding/charge-axis.md,
line 59. Right translation in the stabilizer reverses the second
coordinate after the group action and conjugates the integrand. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N}

theorem circleForm_pole (hij : i ≠ j) :
    circleForm i j (LinearIsometryEquiv.refl ℝ (SpinSpace N)) (pole i) = 1 := by
  simp [circleForm_apply, pole_apply, hij.symm]

theorem uniformFix_right (i : Fin N) : (uniformFix i).toMeasure.IsMulRightInvariant := by
  constructor
  intro g
  have : IsProbabilityMeasure ((uniformFix i).toMeasure.map (· * g)) :=
    ⟨by rw [Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure
    ((uniformFix i).toMeasure.map (· * g)) (uniformFix i).toMeasure

theorem integral_circleForm_pole (hij : i ≠ j) (l : ℕ) (s : Spin N) :
    (∫ g : ↥(fixGroup i), (circleForm i j (LinearIsometryEquiv.refl ℝ (SpinSpace N))
      (spinAction g.val s.val)) ^ l ∂(uniformFix i).toMeasure) =
      (↑((zonal i j l).eval (s.val i)) : ℂ) := by
  let F := circleForm i j (LinearIsometryEquiv.refl ℝ (SpinSpace N))
  let f (g : ↥(fixGroup i)) := (F (spinAction g.val s.val)) ^ l
  have hf : Continuous f := (F.continuous_of_finiteDimensional.comp
    ((continuous_fixAction i).comp (continuous_id'.prodMk continuous_const))).pow l
  have hi : Integrable f (uniformFix i).toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨U,hu,hj⟩ := exists_fix_of_norm_eq i (x := pole j) (y := -pole j)
    (norm_neg _).symm (by simp [pole_apply, hij])
  obtain ⟨h,he⟩ := exists_fixGroup (i := i) U hu
  have hj' (x : SpinSpace N) : U x j = -x j := by
    have hm := U.inner_map_map (pole j) x
    rw [hj, inner_neg_left, inner_pole, inner_pole] at hm
    exact neg_eq_iff_eq_neg.mp hm
  have hi' (x : SpinSpace N) : U x i = x i := by
    rw [← he, spinAction_coord]
  have hc (g : ↥(fixGroup i)) : f (g * h) = conj (f g) := by
    simp [f, F, Subgroup.coe_mul, spinAction_mul_apply, he, circleForm_apply, hi', hj']
  have := uniformFix_right i
  have hc' := integral_mul_right_eq_self (μ := (uniformFix i).toMeasure) f h
  simp only [hc, integral_conj] at hc'
  apply Complex.ext
  · rw [Complex.ofReal_re, zonal_spin hij]
    exact (integral_re hi).symm
  · rw [Complex.ofReal_im]
    exact Complex.conj_eq_iff_im.mp hc'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
