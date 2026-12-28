module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! # Global sign symmetry of the scalar field and mixed moments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

variable {s q : ℕ → ℕ}

private theorem continuous_reading_law (μ : FieldLaw 1) :
    Continuous fun f : RealTest => μ.map (fun ω => ω (componentTest 0 f)) := by
  rw [continuous_iff_continuousAt]
  intro f
  have hc : Continuous (componentTest (N := 1) 0) :=
    (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)))).continuous
  have ht : TendstoInDistribution
      (fun g : RealTest => fun ω : SpinField.Field 1 => ω (componentTest 0 g)) (𝓝 f)
      (fun ω => ω (componentTest 0 f)) (fun _ => μ.toMeasure) μ.toMeasure :=
    tendstoInDistribution_of_ae_tendsto
      (fun g => (Law.measurable_eval g).aemeasurable) (Law.measurable_eval f).aemeasurable
      (ae_of_all _ fun ω => (ω.continuous.comp hc).tendsto f)
  exact ht.tendsto

/-- Density removes the support condition from sign symmetry. -/
theorem scalar_symmetry (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ) (f : RealTest) :
    μ.map (fun ω => ω (componentTest 0 f)) = μ.map (fun ω => ω (componentTest 0 (-f))) := by
  have hc := continuous_reading_law μ
  refine SchwartzMap.dense_hasCompactSupport.induction
    (P := fun g => μ.map (fun ω => ω (componentTest 0 g)) =
      μ.map (fun ω => ω (componentTest 0 (-g)))) ?_
    (isClosed_eq hc (hc.comp continuous_neg)) f
  intro g hg
  refine (reading_symmetry h hs hq hl hg).trans ?_
  simp only [componentTest, map_neg]

/-- The equality of all one-dimensional projections determines the
entire joint law on the strong Schwartz dual. -/
theorem field_symmetry (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ) :
    μ = μ.map (fun ω => -ω) := by
  apply OrderedPhase.fieldLaw_ext_of_map_eval
  intro g
  have hh : componentTest 0 (projectTest 0 g) = g := by
    have he := sum_component_project g
    change (∑ i : Fin 1, componentTest (N := 1) i (projectTest (N := 1) i g)) = g at he
    rw [Fin.sum_univ_one] at he
    exact he
  have he : componentTest 0 (-(projectTest 0 g)) = -g := by
    rw [componentTest, map_neg]
    exact congrArg Neg.neg hh
  have hsym := congrArg ProbabilityMeasure.toMeasure
    (scalar_symmetry h hs hq hl (projectTest 0 g))
  simp only [he, hh, map_neg, ProbabilityMeasure.toMeasure_map] at hsym
  have hn : Measurable (fun ω : SpinField.Field 1 => -ω) := by fun_prop
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (continuous_eval_const _).measurable hn]
  exact hsym

/-- Every odd joint moment vanishes, without any restriction on the
supports or the relative positions of the tests. -/
theorem odd_mixed_moment (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ)
    {m : ℕ} (hm : Odd m) (u : Fin m → SpinTest 1) :
    mixedMoment μ u = 0 := by
  have hc : Continuous (fun ω : SpinField.Field 1 => ∏ i, ω (u i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  have hn : Measurable (fun ω : SpinField.Field 1 => -ω) := by fun_prop
  have hi := integral_map (μ := μ.toMeasure) hn.aemeasurable hc.aestronglyMeasurable
  rw [← ProbabilityMeasure.toMeasure_map, ← field_symmetry h hs hq hl] at hi
  simp only [neg_apply, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin, hm.neg_one_pow, neg_one_mul, integral_neg] at hi
  exact neg_eq_self.mp hi.symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
