module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Base
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Polar

/-! Identification of conditional and product densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream

open MeasureTheory
open scoped ENNReal

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {f : X → Y → Z} {g : X × Z → ℝ}

/-- A change of variables in the second factor, depending on the first. -/
theorem conditional [SFinite ν] [SFinite ρ] (hf : Measurable (Function.uncurry f))
    (hg : Measurable g)
    (hfg : ∀ x, MeasurePreserving (f x) ν
      (ρ.withDensity fun z => ENNReal.ofReal (g (x,z)))) :
    MeasurePreserving (fun p : X × Y => (p.1, f p.1 p.2)) (μ.prod ν)
      ((μ.prod ρ).withDensity fun p => ENNReal.ofReal (g p)) := by
  have h : Measurable (fun p : X × Y => (p.1, f p.1 p.2)) := measurable_fst.prodMk hf
  refine ⟨h,?_⟩
  ext s hs
  rw [Measure.map_apply h hs,Measure.prod_apply (h hs),withDensity_apply _ hs,
    ← lintegral_indicator hs,lintegral_prod _ (hg.ennreal_ofReal.indicator hs).aemeasurable]
  refine lintegral_congr fun x => ?_
  change ν (f x ⁻¹' (Prod.mk x ⁻¹' s)) = _
  have hS : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  rw [← Measure.map_apply (hfg x).measurable hS,(hfg x).map_eq,
    withDensity_apply _ hS,← lintegral_indicator hS]
  rfl

theorem pi_density {ι : Type} [Fintype ι] {M : ι → Measure Y}
    [∀ i, SigmaFinite (M i)] [SigmaFinite ν] {d : ι → Y → ℝ}
    (hc : ∀ i, Measurable (d i)) (hd : ∀ i y, 0 ≤ d i y)
    (he : ∀ i, M i = ν.withDensity fun y => ENNReal.ofReal (d i y)) :
    Measure.pi M = (Measure.pi fun _ => ν).withDensity
      (fun y => ENNReal.ofReal (∏ i, d i (y i))) := by
  have h : ∀ i, SigmaFinite (ν.withDensity (fun y => ENNReal.ofReal (d i y))) := fun i => by
    rw [← he]
    infer_instance
  rw [funext he, Stiffness.Predict.pi_withDensity (fun i => (hc i).ennreal_ofReal)]
  exact congrArg _ <| funext fun y =>
    (ENNReal.ofReal_prod_of_nonneg (f := fun i => d i (y i)) fun i _ => hd i _).symm

theorem prod_density [SFinite ν] {q : Measure X} {d : X → ℝ}
    (hc : Measurable d) (hd : ∀ x, 0 ≤ d x)
    (he : q = μ.withDensity fun x => ENNReal.ofReal (d x))
    {u : X × Y → ℝ} (hu : Measurable u) :
    (q.prod ν).withDensity (fun p => ENNReal.ofReal (u p)) =
      (μ.prod ν).withDensity (fun p => ENNReal.ofReal (d p.1 * u p)) := by
  rw [he,prod_withDensity_left hc.ennreal_ofReal,← withDensity_mul _
    (f := fun p : X × Y => ENNReal.ofReal (d p.1))
    (hc.ennreal_ofReal.comp measurable_fst) hu.ennreal_ofReal]
  exact congrArg _ <| funext fun p => (ENNReal.ofReal_mul (hd p.1)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream
end
