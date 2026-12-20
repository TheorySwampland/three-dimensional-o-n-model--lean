module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Polynomial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Period
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Joint domination for vector readings, embedding/polynomial.md, lines 83–98.
In the equal-exponent Hölder estimate, first subtract the scalar log bounds.
Jensen's inequality for the normalized exponentials then costs one factor
of the number of coordinates in the final Dirichlet bound. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open MeasureTheory StatMech.FrontierA Infrared

private theorem integral_exp_sum_le_one {I X : Type} [Fintype I] [Nonempty I]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (F : I → X → ℝ) (hc : ∀ i, Continuous (F i))
    (h : ∀ i, (∫ x, Real.exp ((Fintype.card I : ℝ) * F i x) ∂μ) ≤ 1) :
    (∫ x, Real.exp (∑ i, F i x) ∂μ) ≤ 1 := by
  let m := (Fintype.card I : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (∑ _i : I, m⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm.ne'
  let G (i : I) (x : X) := m⁻¹ * Real.exp (m * F i x)
  have hi (i) : Integrable (G i) μ :=
    (((hc i).const_mul m).rexp.const_mul m⁻¹).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (x : X) : Real.exp (∑ i, F i x) ≤ ∑ i, G i x := by
    simpa only [smul_eq_mul, inv_mul_cancel_left₀ hm.ne', G] using
      convexOn_exp.map_sum_le (p := fun i => m * F i x) (w := fun _ => m⁻¹)
        (fun _ _ => (inv_pos.mpr hm).le) hw (fun _ _ => Set.mem_univ _)
  have hf : Continuous (fun x => Real.exp (∑ i, F i x)) :=
    (continuous_finsetSum _ fun i _ => hc i).rexp
  refine (integral_mono (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_finsetSum _ (fun i _ => hi i)) hj).trans ?_
  rw [integral_finsetSum _ (fun i _ => hi i), ← hw]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold G
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (inv_pos.mpr hm).le (h i)

variable {N M : ℕ+} {β : ℝ} {Q : Spin N → SpinSpace M}

theorem exists_vector_bound (hc : Continuous Q)
    (hd : ∀ j : Fin M, Dominated β (fun x => Q x j)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {k : ℕ} (g : Periodic.Fields M k) (t : ℝ),
      (∫ η, Real.exp (t * ∑ j, isingTorusDirichletBilinear (g j) (fun y => Q (η y) j))
        ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
        Real.exp (t^2 * (D * Periodic.energy g) / 2) := by
  choose C hC hb using hd
  obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  let m := (Fintype.card (Fin M) : ℝ)
  let D := m * C j₀
  refine ⟨D, mul_nonneg (Nat.cast_nonneg _) (hC _), ?_⟩
  intro k g t
  let L (j : Fin M) (η : Periodic.Config N k) :=
    ∑ y, torusLaplace (g j) y * Q (η y) j
  let F (j : Fin M) (η : Periodic.Config N k) :=
    t * L j η - t^2 * (D * isingTorusDirichlet (g j)) / 2
  have hf (j) : Continuous (F j) := by
    have hL : Continuous (L j) := continuous_finsetSum _ fun y _ =>
      ((EuclideanSpace.proj j).continuous.comp (hc.comp (continuous_apply y))).const_mul _
    exact (hL.const_mul t).sub continuous_const
  have he (η : Periodic.Config N k) : (∑ j, F j η) =
      t * (∑ j, isingTorusDirichletBilinear (g j) (fun y => Q (η y) j)) -
        t^2 * (D * Periodic.energy g) / 2 := by
    simp only [F, L, Periodic.energy, torus_dirichlet_laplace, torusLaplace,
      Finset.sum_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  rw [← div_le_one (Real.exp_pos _), ← integral_div]
  simp_rw [← Real.exp_sub, ← he]
  refine integral_exp_sum_le_one _ F hf fun j => ?_
  have hj : Bound β (fun x => Q x j) (C j₀) :=
    Bound.mono (@hb j) (hmax j (Finset.mem_univ j))
  have hu := hj.smul (m * t) (g j)
  have hscale (η : Periodic.Config N k) : m * F j η =
      (∑ y, torusLaplace (g j) y * (m * t * Q (η y) j)) -
        C j₀ * (m * t)^2 * isingTorusDirichlet (g j) / 2 := by
    dsimp only [F, L]
    rw [mul_sub, ← mul_assoc m t, Finset.mul_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
      (by unfold D; ring)
  change (∫ η, Real.exp (m * F j η) ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤ 1
  simp_rw [hscale, Real.exp_sub, integral_div]
  exact (div_le_one (Real.exp_pos _)).mpr hu

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
