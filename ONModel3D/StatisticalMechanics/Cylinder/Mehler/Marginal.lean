module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Law
import Mathlib.Tactic

/-! Each layer has independent centered Gaussian coordinates with the same enlarged variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

theorem swap_preserving (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurePreserving Prod.swap (law I u v) (law I u v) := by
  unfold law
  refine Four.Normal.preserving_density Measure.measurePreserving_swap
    (continuous_joint u v).measurable.ennreal_ofReal ?_
  rintro ⟨x,y⟩
  simp only [Prod.swap_prod_mk, joint, symmetric hu x y, symmetric hv x y]

theorem fst_preserving (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurePreserving Prod.fst (law I u v) (Four.Mesh.step I (variance u v)) := by
  have hs := shear_preserving I hu hv
  refine ⟨measurable_fst, ?_⟩
  rw [← hs.map_eq, Measure.map_map measurable_fst hs.measurable]
  exact (measurePreserving_fst (μ := Four.Mesh.step I (variance u v))
    (ν := Four.Mesh.step I (bridge u v))).map_eq

theorem snd_preserving (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurePreserving Prod.snd (law I u v) (Four.Mesh.step I (variance u v)) :=
  (fst_preserving I hu hv).comp (swap_preserving I hu hv)

theorem mean_fst (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (i : I) :
    (∫ p, p.1 i ∂law I u v) = 0 :=
  ((Four.Mesh.coordinate_preserving _ i).comp (fst_preserving I hu hv)).hasLaw.integral_eq.trans
    integral_id_gaussianReal

theorem mean_snd (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (i : I) :
    (∫ p, p.2 i ∂law I u v) = 0 :=
  ((Four.Mesh.coordinate_preserving _ i).comp (snd_preserving I hu hv)).hasLaw.integral_eq.trans
    integral_id_gaussianReal

variable [DecidableEq I]

theorem cov_projection {μ : Measure (Pair I)} {p : Pair I → I → ℝ}
    (h : MeasurePreserving p μ (Four.Mesh.step I t)) (ht : 0 < t) (i j : I) :
    cov[fun x => p x i, fun x => p x j; μ] = if i = j then t else 0 := by
  have he := covariance_map_fun (μ := μ) (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable h.measurable.aemeasurable
  rw [h.map_eq] at he
  exact he.symm.trans (Four.Mesh.cov_axis ht i j)

theorem cov_fst (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (i j : I) :
    cov[fun p => p.1 i, fun p => p.1 j; law I u v] = if i = j then variance u v else 0 :=
  cov_projection (fst_preserving I hu hv) (variance_pos hu hv) i j

theorem cov_snd (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (i j : I) :
    cov[fun p => p.2 i, fun p => p.2 j; law I u v] = if i = j then variance u v else 0 :=
  cov_projection (snd_preserving I hu hv) (variance_pos hu hv) i j

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
