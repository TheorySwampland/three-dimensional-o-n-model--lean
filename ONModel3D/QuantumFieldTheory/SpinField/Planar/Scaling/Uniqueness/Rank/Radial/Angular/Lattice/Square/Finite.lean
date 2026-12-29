module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Square.Definition
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The aligned exterior spin is the unit circle element, so extending
by it respects both products and quotients of the two angle samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral
open StatisticalMechanics.FixedCenter.Four NonGaussian.Bridge

variable {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site)

private def extend (z : ↥Λ → Circle) : Site → Circle :=
  XY.points Site (fillRegion Λ XY.aligned ((XY.points ↥Λ).symm z))

private theorem continuous_extend : Continuous (extend Λ) :=
  (XY.points Site).continuous.comp
    ((continuous_fill Λ XY.aligned).comp (XY.points ↥Λ).symm.continuous)

private theorem extend_at (z : ↥Λ → Circle) (x : Site) :
    extend Λ z x = if h : x ∈ Λ then z ⟨x,h⟩ else 1 := by
  change XY.point (fillRegion Λ XY.aligned ((XY.points ↥Λ).symm z) x) = _
  by_cases h : x ∈ Λ
  · rw [fillRegion,dite_eq_left h,dite_eq_left h]
    exact XY.point.apply_symm_apply _
  rw [fillRegion,dite_eq_right h,dite_eq_right h]
  exact XY.point_axis

private def restrict (F : Replica.Reading Site) : Replica.Reading ↥Λ :=
  F.comp ⟨Prod.map (extend Λ) (extend Λ),(continuous_extend Λ).prodMap (continuous_extend Λ)⟩

private theorem restrict_square {F : Replica.Reading Site} (hf : Replica.Square F) :
    Replica.Square (restrict Λ F) := by
  obtain ⟨f,hf⟩ := hf
  refine ⟨f.comp ⟨_,continuous_extend Λ⟩,fun x y => ?_⟩
  have hd : extend Λ (x/y) = extend Λ x / extend Λ y := by
    funext j
    by_cases h : j ∈ Λ <;> simp [extend_at,h]
  have hm : extend Λ (x*y) = extend Λ x * extend Λ y := by
    funext j
    by_cases h : j ∈ Λ <;> simp [extend_at,h]
  change F (extend Λ (x/y),extend Λ (x*y)) = f (extend Λ x) * f (extend Λ y)
  rw [hd,hm,hf]

include hβ in
private theorem weight_eq (η : Pattern 2 Λ) :
    XY.angleWeight (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling 1 (XY.points ↥Λ η) =
      weight β Λ 0 η := by
  have he := XY.Current.angleWeight_internal .blue β (Finset.Subset.refl Λ) (XY.points ↥Λ η)
  rw [XY.Current.interaction_internal] at he
  rw [freeGraph_charge]
  exact he.trans (XY.free_weight β (Finset.Subset.refl Λ) η).symm

private theorem pushed :
    (XY.freeLaw β Λ).toMeasure.map (XY.points Site) =
      (Word.law (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling).map (extend Λ) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let G : C(SpinConfiguration 2,ℝ) :=
    ⟨fun σ => F (XY.points Site σ),F.continuous.comp (XY.points Site).continuous⟩
  rw [integral_map (XY.points Site).measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map (continuous_extend Λ).measurable.aemeasurable F.continuous.aestronglyMeasurable]
  change (∫ σ, G σ ∂(XY.freeLaw β Λ).toMeasure) = _
  have hm (T : (↥Λ → Circle) → ℝ) :=
    (XY.points_preserving ↥Λ).integral_comp (XY.points ↥Λ).measurableEmbedding T
  rw [XY.freeLaw,integral_volumeLaw,finiteExpectation,Word.integral_law,XY.angleAverage,
    XY.partition,← hm _,← hm _]
  simp only [weight_eq hβ Λ,extend,Homeomorph.symm_apply_apply]
  rfl

include hβ in
theorem finite_nonneg {F : Replica.Reading Site} (hf : Replica.Square F) :
    0 ≤ average (XY.freeLaw β Λ) F := by
  let g := freeGraph hβ Λ
  have ht := (XY.points Site).measurable
  have he := (continuous_extend Λ).measurable
  have h := (restrict_square Λ hf).nonneg (q := g.charge) g.nonneg
  change 0 ≤ ∫ z, F (Prod.map (XY.points Site) (XY.points Site) z)
    ∂(XY.freeLaw β Λ).toMeasure.prod (XY.freeLaw β Λ).toMeasure
  rw [← integral_map (ht.prodMap ht).aemeasurable F.continuous.aestronglyMeasurable,
    ← Measure.map_prod_map _ _ ht ht,pushed hβ Λ,Measure.map_prod_map _ _ he he,
    integral_map (he.prodMap he).aemeasurable F.continuous.aestronglyMeasurable]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
