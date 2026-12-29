module

public import Mathlib.Probability.Independence.Basic

/-! Projection to the first two coordinates of the five-hole product measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

theorem pair (P : Fin 5 → Measure X) [∀ i, IsProbabilityMeasure (P i)] :
    MeasurePreserving (fun p : Fin 5 → X => (p 0,p 1)) (Measure.pi P) ((P 0).prod (P 1)) := by
  have h := iIndepFun_pi (μ := P) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h01 := h.indepFun (i := 0) (j := 1) (by decide)
  have hm := h01.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_apply 1).aemeasurable
  refine ⟨(measurable_pi_apply 0).prodMk (measurable_pi_apply 1), hm.trans ?_⟩
  rw [(measurePreserving_eval P 0).map_eq, (measurePreserving_eval P 1).map_eq]

theorem pair_ae (P : Fin 5 → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {F : X → X → Prop} (hF : MeasurableSet {p : X × X | F p.1 p.2})
    (h : ∀ᵐ p ∂Measure.pi P, F (p 0) (p 1)) :
    ∀ᵐ x ∂P 0, ∀ᵐ y ∂P 1, F x y := by
  apply (Measure.ae_prod_iff_ae_ae hF).mp
  rw [← (pair P).map_eq]
  exact (ae_map_iff (pair P).measurable.aemeasurable hF).mpr h

theorem pair_lift (P : Fin 5 → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {F : X → X → Prop} (hF : MeasurableSet {p : X × X | F p.1 p.2})
    (h : ∀ᵐ x ∂P 0, ∀ᵐ y ∂P 1, F x y) :
    ∀ᵐ p ∂Measure.pi P, F (p 0) (p 1) :=
  (pair P).quasiMeasurePreserving.ae ((Measure.ae_prod_iff_ae_ae hF).mpr h)

theorem double_lift (P Q : Measure X) {F : X → X → Prop}
    (h : ∀ᵐ x ∂P, ∀ᵐ y ∂Q, F x y) :
    ∀ᵐ x ∂P, ∀ᵐ x' ∂P, ∀ᵐ y ∂Q, ∀ᵐ y' ∂Q,
      F x y ∧ F x y' ∧ F x' y ∧ F x' y' := by
  filter_upwards [h] with x hx
  filter_upwards [h] with x' hx'
  filter_upwards [hx,hx'] with y hy hy'
  filter_upwards [hx,hx'] with y' hz hz'
  exact ⟨hy,hz,hy',hz'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
