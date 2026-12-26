module

public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Local
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The complement of the cap is exponentially negligible. Thus the
normalizing constant has the same leading term as the cap integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace

open MeasureTheory Direction Filter
open scoped Topology

theorem exterior_le (N : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (cap N)ᶜ, angular t (north N) x ∂sphereLaw N) ≤ Real.exp (-(1/2)*t) := by
  have hi : Integrable (fun _ : Spin N => Real.exp (-(1/2)*t)) (sphereLaw N) :=
    integrable_const _
  refine (setIntegral_mono_on (integrable_angular _ _).integrableOn hi.integrableOn
    (measurable_cap N).compl ?_).trans ?_
  · intro x hx
    have he : x.val 0 < 1/2 := lt_of_not_ge hx
    rw [angular_north,Real.exp_le_exp,mul_comm _ t]
    exact mul_le_mul_of_nonneg_left (by linarith only [he]) ht
  simpa only [integral_const,probReal_univ,one_smul] using
    setIntegral_le_integral (s := (cap N)ᶜ) hi (ae_of_all _ fun _ => (Real.exp_pos _).le)

theorem exterior_limit (N : ℕ+) :
    Tendsto (fun t : ℝ => t ^ Shape.d N *
      (∫ x in (cap N)ᶜ, angular t (north N) x ∂sphereLaw N)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (Shape.d N) (1/2) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht _)
      (integral_nonneg fun x => (angular_pos t (north N) x).le)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact mul_le_mul_of_nonneg_left (exterior_le N ht) (Real.rpow_nonneg ht _)

theorem asymptotic (N : ℕ+) :
    Tendsto (fun t : ℝ => t ^ Shape.d N * b N t) atTop (𝓝 (Shape.cN N)) := by
  have h := (cap_limit N).add (exterior_limit N)
  rw [add_zero] at h
  refine h.congr fun t => ?_
  rw [← mul_add, integral_add_compl (measurable_cap N) (integrable_angular t (north N)),b]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace
end
