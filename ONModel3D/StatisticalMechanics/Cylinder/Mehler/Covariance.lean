module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Marginal
import Mathlib.Tactic

/-! The covariance between the two layers and its sum and difference components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

theorem source_left (u v : ℝ) (i : I) :
    MemLp (fun p => p.1 i) 2 (source I u v) :=
  ((Four.Mesh.coordinate_preserving _ i).comp
    measurePreserving_fst).hasLaw.hasGaussianLaw.memLp_two

theorem source_right (u v : ℝ) (i : I) :
    MemLp (fun p => p.2 i) 2 (source I u v) :=
  ((Four.Mesh.coordinate_preserving _ i).comp
    measurePreserving_snd).hasLaw.hasGaussianLaw.memLp_two

theorem slope_variance (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    slope u v * variance u v = cross u v := by
  rw [slope, variance, cross, ← mul_div_assoc,
    div_mul_cancel₀ _ (add_pos zero_lt_one (mul_mem hu hv).1).ne']

theorem cov_cross [DecidableEq I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (i j : I) :
    cov[fun p => p.1 i, fun p => p.2 j; law I u v] =
      if i = j then cross u v else 0 := by
  have hs := shear_preserving I hu hv
  have h₀ : cov[fun p => p.1 i, fun p => p.2 j; source I u v] = 0 :=
    (indepFun_prod (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
      (source_left u v i) (source_right u v j)
  have he : cov[fun p => p.1 i, fun p => p.1 j; source I u v] =
      if i = j then variance u v else 0 :=
    cov_projection measurePreserving_fst (variance_pos hu hv) i j
  rw [← hs.map_eq, covariance_map_fun (by fun_prop) (by fun_prop) hs.measurable.aemeasurable]
  change cov[fun p => p.1 i, (fun p => slope u v * p.1 j) + (fun p => p.2 j);
    source I u v] = _
  rw [covariance_add_right (source_left u v i) ((source_left u v j).const_mul _)
    (source_right u v j), h₀, add_zero, covariance_const_mul_right, he]
  split
  · exact slope_variance hu hv
  · exact mul_zero _

theorem plus (u v : ℝ) :
    variance u v + cross u v = (1 + u) * (1 + v) / (1 - u * v) := by
  rw [variance, cross, ← add_div]
  ring

theorem minus (u v : ℝ) :
    variance u v - cross u v = (1 - u) * (1 - v) / (1 - u * v) := by
  rw [variance, cross, ← sub_div]
  ring

theorem plus_same (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    variance u u + cross u u = (1 + u) / (1 - u) := by
  rw [plus, div_eq_div_iff (sub_pos.mpr (mul_mem hu hu).2).ne' (sub_pos.mpr hu.2).ne']
  ring

theorem minus_same (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    variance u u - cross u u = (1 - u) / (1 + u) := by
  rw [minus, div_eq_div_iff (sub_pos.mpr (mul_mem hu hu).2).ne' (add_pos zero_lt_one hu.1).ne']
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
