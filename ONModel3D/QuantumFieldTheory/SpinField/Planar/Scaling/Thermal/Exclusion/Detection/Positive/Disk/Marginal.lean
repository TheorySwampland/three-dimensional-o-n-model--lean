module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Column

/-! Average the conditional square density in the critical Gibbs
law. This yields a continuous, strictly positive marginal of the
observed square at each lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Wall (predict)

def normalized (h : ℕ) : C(SpinConfiguration 2 × Config (Patch h),ℝ) :=
  ⟨fun z => Square.density h z.1 z.2 / Square.mass h z.1,
    (by fun_prop : Continuous (fun z : SpinConfiguration 2 × Config (Patch h) =>
      Square.density h z.1 z.2)).div ((Square.mass h).continuous.comp continuous_fst)
      (fun z => (Square.mass_pos h z.1).ne')⟩

theorem normalized_pos (h : ℕ) (σ : SpinConfiguration 2) (x : Config (Patch h)) :
    0 < normalized h (σ,x) :=
  div_pos (show 0 < Square.density h σ x from Real.exp_pos _) (Square.mass_pos h σ)

def marginal (h : ℕ) : Test (Patch h) :=
  ⟨fun x => ∫ σ, normalized h (σ,x) ∂vacuum,by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := vacuum)
        (f := fun x σ => normalized h (σ,x))
        ((normalized h).continuous.comp continuous_swap) isCompact_univ⟩

theorem strict {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    show support f = Set.univ from Set.eq_univ_of_forall (fun x => (hp x).ne'),measure_univ]
  exact one_pos

theorem marginal_pos (h : ℕ) (x : Config (Patch h)) : 0 < marginal h x :=
  strict ((normalized h).continuous.comp (continuous_id.prodMk continuous_const))
    (fun σ => normalized_pos h σ x)

theorem law (f : Test (Patch h)) :
    (∫ σ, f (coord h σ) ∂vacuum) = ∫ x, f x * marginal h x ∂prior (Patch h) := by
  let F := f.comp (coord h)
  have hp : (∫ σ, F σ ∂vacuum) = ∫ σ, predict (square h) F σ ∂vacuum := by
    simpa only [mul_one] using Wall.pull (A := square h) F (H := fun _ => 1)
      measurable_const (fun _ _ _ => rfl) (integrable_const _)
  have he (σ : SpinConfiguration 2) (x : Config (Patch h)) :
      F (fillRegion (square h) σ x) = f x := by
    refine congrArg f (funext fun i => ?_)
    change fillRegion (square h) σ x i.val = _
    rw [fillRegion,dite_eq_left i.property]
  let G := fun σ x => f x * normalized h (σ,x)
  have hc : Continuous (uncurry G) := (f.continuous.comp continuous_snd).mul (normalized h).continuous
  have hi : Integrable (uncurry G) (vacuum.prod (prior (Patch h))) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine hp.trans (Eq.trans ?_ ((integral_integral_swap (f := G) hi).trans ?_))
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    change ((∫ x, F (fillRegion (square h) σ x) * Square.density h σ x ∂prior (Patch h)) /
      Square.mass h σ) = ∫ x, G σ x ∂prior (Patch h)
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [he,mul_div_assoc]
    rfl
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact integral_const_mul (f x) (fun σ => normalized h (σ,x))

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
