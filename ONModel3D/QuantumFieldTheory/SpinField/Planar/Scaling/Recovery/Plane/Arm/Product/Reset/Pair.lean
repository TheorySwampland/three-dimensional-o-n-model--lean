module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Table

/-! Regroup the independent variables of a pair of conditional records. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]

theorem ends_measurable : Measurable (ends (C := C) (A := A) (B := B)) :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

theorem rect_measurable {u v : Set (C × A × B)} (hu : MeasurableSet u) (hv : MeasurableSet v) :
    MeasurableSet (rect u v) :=
  ends_measurable (hu.prod hv)

private def cross (z : (A × A) × (B × B)) : (A × B) × (A × B) :=
  ((z.1.1,z.2.1), (z.1.2,z.2.2))

private theorem cross_preserving (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] :
    MeasurePreserving cross ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have h₁ := measurePreserving_prodAssoc μ μ (ν.prod ν)
  have h₂ := (MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc μ ν ν).symm MeasurableEquiv.prodAssoc)
  have h₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ν))
  have h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν μ ν)
  have h₅ := (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

private theorem ae_four (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    {p : (A × A) × (B × B) → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂((μ.prod μ).prod (ν.prod ν)), p z) ↔
      ∀ᵐ a ∂μ, ∀ᵐ a' ∂μ, ∀ᵐ b ∂ν, ∀ᵐ b' ∂ν, p ((a,a'),(b,b')) := by
  have hm : MeasurableSet {a : A × A | ∀ᵐ b ∂ν.prod ν, p (a,b)} :=
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage
      (measurable_measure_prodMk_left (ν := ν.prod ν) hp.compl)
  rw [Measure.ae_prod_iff_ae_ae hp, Measure.ae_prod_iff_ae_ae hm]
  refine eventually_congr (.of_forall fun a => eventually_congr (.of_forall fun a' => ?_))
  exact Measure.ae_prod_iff_ae_ae (hp.preimage (measurable_prodMk_left (x := (a,a'))))

namespace Table

variable (D : Table C A B) {p : Pair C A B → Prop}

private theorem pairs_ae_cross (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂D.pairs, p z) ↔
      ∀ᵐ c ∂D.ρ, ∀ᵐ z ∂((D.μ c).prod (D.μ c)).prod ((D.ν c).prod (D.ν c)), p (c, cross z) := by
  rw [pairs, Measure.ae_compProd_iff hp]
  refine eventually_congr (.of_forall fun c => ?_)
  simp only [Kernel.prod_apply]
  have h := cross_preserving (D.μ c) (D.ν c)
  have he := ae_map_iff h.aemeasurable (hp.preimage (measurable_prodMk_left (x := c)))
  rw [h.map_eq] at he
  exact he

theorem pairs_ae_left (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂D.pairs, p z) ↔
      ∀ᵐ c ∂D.ρ, ∀ᵐ a ∂D.μ c, ∀ᵐ a' ∂D.μ c, ∀ᵐ b ∂D.ν c, ∀ᵐ b' ∂D.ν c,
        p (c,(a,b),(a',b')) := by
  rw [D.pairs_ae_cross hp]
  refine eventually_congr (.of_forall fun c => ?_)
  exact ae_four (D.μ c) (D.ν c) (hp.preimage (measurable_prodMk_left.comp
    (cross_preserving (D.μ c) (D.ν c)).measurable))

theorem pairs_ae (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂D.pairs, p z) ↔
      ∀ᵐ c ∂D.ρ, ∀ᵐ b ∂D.ν c, ∀ᵐ b' ∂D.ν c, ∀ᵐ a ∂D.μ c, ∀ᵐ a' ∂D.μ c,
        p (c,(a,b),(a',b')) := by
  rw [D.pairs_ae_cross hp]
  refine eventually_congr (.of_forall fun c => ?_)
  have hm : MeasurableSet {z : (A × A) × (B × B) | p (c, cross z)} :=
    hp.preimage (measurable_prodMk_left.comp (cross_preserving (D.μ c) (D.ν c)).measurable)
  have hswap := Measure.measurePreserving_swap
    (μ := (D.ν c).prod (D.ν c)) (ν := (D.μ c).prod (D.μ c))
  have he := ae_map_iff hswap.aemeasurable hm
  rw [hswap.map_eq] at he
  exact he.trans (ae_four (D.ν c) (D.μ c) (hm.preimage measurable_swap))

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
