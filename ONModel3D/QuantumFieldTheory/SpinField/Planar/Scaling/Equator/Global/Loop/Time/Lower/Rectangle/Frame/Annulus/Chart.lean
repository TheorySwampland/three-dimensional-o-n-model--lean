module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Table
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Kernel.Composition.Lemmas

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X]

@[expose] def twoSlotsCoords : (C × (Fin 2 → X)) ≃ᵐ (C × X × X) :=
  (MeasurableEquiv.refl C).prodCongr MeasurableEquiv.finTwoArrow

variable (q : Chart (Fin 2) C X) (D : Reset.Table C X X)
  (hρ : D.ρ = q.base) (hμ : D.μ = q.slot 0) (hν : D.ν = q.slot 1)

include hρ hμ hν

theorem twoSlotsCoords_preserving :
    MeasurePreserving (twoSlotsCoords (C := C) (X := X)) q.law D.law := by
  let f : (Fin 2 → X) ≃ᵐ X × X := MeasurableEquiv.finTwoArrow
  have hmap : (joint q.slot).map f = D.μ ×ₖ D.ν := by
    apply Kernel.ext
    intro c
    rw [Kernel.map_apply _ f.measurable, joint_apply, Kernel.prod_apply, hμ, hν]
    exact (measurePreserving_piFinTwo (fun i => q.slot i c)).map_eq
  refine ⟨twoSlotsCoords.measurable, ?_⟩
  change (q.base.compProd (joint q.slot)).map (Prod.map id f) = D.law
  rw [← Measure.compProd_map f.measurable, hmap, ← hρ, Reset.Table.law]

theorem twoSlots_preserving :
    MeasurePreserving (fun z : C × (Fin 2 → X) => (z.1, z.2 0, z.2 1)) q.law D.law :=
  twoSlotsCoords_preserving q D hρ hμ hν

/-- The two conditional coordinate laws identify their complex L² spaces by pullback. -/
def twoSlots : Lp ℂ 2 D.law ≃ₗᵢ[ℂ] q.space := by
  let e : (C × (Fin 2 → X)) ≃ᵐ (C × X × X) := twoSlotsCoords
  have hp : MeasurePreserving e q.law D.law := twoSlotsCoords_preserving q D hρ hμ hν
  have hb := MeasurePreserving.symm e hp
  refine LinearIsometryEquiv.ofLinearIsometry (Lp.compMeasurePreservingₗᵢ ℂ e hp)
    (Lp.compMeasurePreservingₗ ℂ e.symm hb) ?_ ?_
  · apply LinearMap.ext
    intro x
    change Lp.compMeasurePreserving e hp (Lp.compMeasurePreserving e.symm hb x) = x
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [e.symm_comp_self] using Lp.compMeasurePreserving_id_apply x
  · apply LinearMap.ext
    intro x
    change Lp.compMeasurePreserving e.symm hb (Lp.compMeasurePreserving e hp x) = x
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [e.self_comp_symm] using Lp.compMeasurePreserving_id_apply x

theorem twoSlots_ae (f : Lp ℂ 2 D.law) :
    ⇑(twoSlots q D hρ hμ hν f) =ᵐ[q.law] fun z => f (z.1, z.2 0, z.2 1) :=
  Lp.coeFn_compMeasurePreserving f (twoSlotsCoords_preserving q D hρ hμ hν)

theorem twoSlots_symm_ae (f : q.space) :
    ⇑((twoSlots q D hρ hμ hν).symm f) =ᵐ[D.law] fun z => f (z.1, ![z.2.1, z.2.2]) :=
  Lp.coeFn_compMeasurePreserving f
    (MeasurePreserving.symm twoSlotsCoords (twoSlotsCoords_preserving q D hρ hμ hν))

theorem twoSlots_conj (F : C × (Fin 2 → X) → ℂ) (hF : Measurable F)
    (hB : ∃ K : ℝ, ∀ z, ‖F z‖ ≤ K) :
    (twoSlots q D hρ hμ hν).symm.conjStarAlgEquiv (multiplier q.law F hF hB) =
      multiplier D.law (fun z => F (z.1, ![z.2.1, z.2.2]))
        (hF.comp twoSlotsCoords.symm.measurable)
        (by obtain ⟨K, hK⟩ := hB; exact ⟨K, fun z => hK (z.1, ![z.2.1, z.2.2])⟩) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm]
  let E := twoSlots q D hρ hμ hν
  have hp := MeasurePreserving.symm twoSlotsCoords (twoSlotsCoords_preserving q D hρ hμ hν)
  apply Lp.ext
  filter_upwards [twoSlots_symm_ae q D hρ hμ hν (multiplier q.law F hF hB (E x)),
    hp.quasiMeasurePreserving.ae_eq_comp (multiplier_ae q.law F hF hB (E x)),
    hp.quasiMeasurePreserving.ae_eq_comp (twoSlots_ae q D hρ hμ hν x),
    multiplier_ae D.law (fun z => F (z.1, ![z.2.1, z.2.2])) _ _ x] with z h₁ h₂ h₃ h₄
  change (E.symm (multiplier q.law F hF hB (E x))) z = _
  rw [h₁, h₄]
  change (multiplier q.law F hF hB (E x)) (twoSlotsCoords.symm z) =
    F (twoSlotsCoords.symm z) * x z
  change (multiplier q.law F hF hB (E x)) (twoSlotsCoords.symm z) =
    F (twoSlotsCoords.symm z) * (E x) (twoSlotsCoords.symm z) at h₂
  change (E x) (twoSlotsCoords.symm z) = x (twoSlotsCoords (twoSlotsCoords.symm z)) at h₃
  rw [h₂, h₃, MeasurableEquiv.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
