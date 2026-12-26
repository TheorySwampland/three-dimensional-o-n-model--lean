module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Quadratic
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Attach
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Attach
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Result
import Mathlib.Tactic

/-! Tilt the spherical measure by one plus the second harmonic. Its Laplace
transform differs from the harmonic by an affine change of scale, which
gives Gaussian domination for every common lattice weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group

open MeasureTheory LeeYang PhaseDiagram Moderate
open Five.Harmonic (second continuous_second)
open scoped InnerProductSpace

variable {N : ℕ+} {a b : Fin N}

open Compare (continuous_coordinate sphere_integrable)
open Moderate.Pressure (planeRatio base integral_base integral_second integrable_site)
open scoped ENNReal

theorem abs_second_le (a b : Fin N) (t : Spin N) : |second a b t| ≤ 1 := by
  have hu (i : Fin N) : t.val i ^ 2 ≤ 1 := by
    simpa using (sq_le_sq.mpr ((Compare.abs_coordinate_le t i).trans (le_abs_self 1)))
  unfold second
  exact abs_le.mpr ⟨by linarith [hu b, sq_nonneg (t.val a)],
    by linarith [hu a, sq_nonneg (t.val b)]⟩

theorem integral_second_exp (a b : Fin N) (u : Spin N) :
    (∫ t : Spin N, second a b t * Real.exp ⟪u.val, t.val⟫_ℝ ∂sphereLaw N) =
      base N * planeRatio N * second a b u := by
  simp only [second, sub_mul]
  erw [integral_sub (integrable_site u ((continuous_coordinate a).pow 2))
    (integrable_site u ((continuous_coordinate b).pow 2)), integral_second, integral_second]
  ring

theorem leaf_second (a b : Fin N) (u : Spin N) :
    Compare.leaf a b 0 0 (second a b) u = planeRatio N * second a b u := by
  simp only [Compare.leaf, Compare.pull_zero, integral_second_exp, integral_base]
  rw [mul_assoc, mul_div_cancel_left₀ _ (Moderate.Pressure.base_pos N).ne']

private def tilt (a b : Fin N) : Measure (Spin N) :=
  (sphereLaw N).withDensity (fun t => ENNReal.ofReal (1 + second a b t))

private theorem tilt_nonneg (t : Spin N) : 0 ≤ 1 + second a b t := by
  linarith only [(abs_le.mp (abs_second_le a b t)).1]

private theorem tilt_probability (a b : Fin N) : IsProbabilityMeasure (tilt a b) := by
  have he : (∫ t : Spin N, second a b t ∂sphereLaw N) = 0 := by
    unfold second
    erw [integral_sub (sphere_integrable ((continuous_coordinate a).pow 2))
      (sphere_integrable ((continuous_coordinate b).pow 2)), Compare.integral_coordinate_sq,
      Compare.integral_coordinate_sq, sub_self]
  erw [isProbabilityMeasure_iff, tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (sphere_integrable
      (continuous_const.add (continuous_second a b))) (.of_forall tilt_nonneg),
    integral_add (integrable_const 1) (sphere_integrable (continuous_second a b)), he]
  simp

private theorem tilt_laplace (a b : Fin N) (u : Spin N) :
    Domination.laplace (tilt a b) Subtype.val u =
      base N + base N * planeRatio N * second a b u := by
  erw [Domination.laplace, tilt, integral_withDensity_eq_integral_toReal_smul
    (measurable_const.add (continuous_second a b).measurable).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.add_apply, ENNReal.toReal_ofReal (tilt_nonneg _), smul_eq_mul, add_mul, one_mul]
  have hi : Integrable (fun t : Spin N => Real.exp ⟪u.val, t.val⟫_ℝ) (sphereLaw N) := by
    simpa only [one_mul] using integrable_site u (f := fun _ => (1 : ℝ)) continuous_const
  rw [integral_add hi (integrable_site u (continuous_second a b)),
    integral_base, integral_second_exp]

theorem dominated_second {β : ℝ} (hβ : 0 < β) (a b : Fin N) :
    ∃ C : ℝ, 0 < C ∧ Dominated β (second a b) C := by
  have := tilt_probability a b
  have ht := Domination.dominated_laplace (ρ := tilt a b) (T := Subtype.val)
    (fun t => (norm_eq_of_mem_sphere t).le) hβ continuous_subtypeVal.measurable
  let z₀ := base N * planeRatio N
  have hp : 0 < z₀ := mul_pos (Moderate.Pressure.base_pos N) (Moderate.Pressure.planeRatio_pos N)
  have hm : 0 < Domination.mixtureScale β := Real.exp_pos _
  refine ⟨17 * Domination.mixtureScale β / z₀ ^ 2, by positivity, fun k w hw g => ?_⟩
  have hg := ht k w hw fun e => g e / z₀
  have he (x y : Spin N) (r : ℝ) :
      r / z₀ * (Domination.laplace (tilt a b) Subtype.val x -
        Domination.laplace (tilt a b) Subtype.val y) = r * (second a b x - second a b y) := by
    rw [tilt_laplace, tilt_laplace, add_sub_add_left_eq_sub, ← mul_sub]
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  simp only [he, div_pow, ← Finset.sum_div] at hg
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact hg

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group
end
