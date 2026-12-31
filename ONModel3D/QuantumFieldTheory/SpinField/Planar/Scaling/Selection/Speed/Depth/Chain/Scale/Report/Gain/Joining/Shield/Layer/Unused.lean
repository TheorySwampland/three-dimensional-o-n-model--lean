module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Delete

/-! The posterior of a local test can be computed after replacing
all unused rows. We compare unnormalized numerators first and use
the same identity for the two normalizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Raw (Evidence Weight Draw pin density)
open Raw.Exchange (Carries)
open Frontier (Bounded Ordered)
open UniqueCFT.Report (Law)
open scoped ENNReal Classical

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {K J : Ordered I A (Pattern 2 Λ)}
    {w v : Weight Λ (∀ i, A i)} {D : Evidence (∀ i, A i)}
    {x : Draw Λ (∀ i, A i)} {P : Finset I}
    {p f : Draw Λ (∀ i, A i) → ℝ}

namespace Delete

variable (h : Change K J P)
    (hw : Carries w ν K (fun z => ENNReal.ofReal (p z)))
    (hv : Carries v ν J (fun z => ENNReal.ofReal (p z)))
    (hp : ∀ z, 0 ≤ p z) (hu : Local P p) (hd : Knows P D)

include h hw hv hp hu hd

theorem Change.sum (hf : Bounded f) (he : Local P f) (x : Draw Λ (∀ i, A i)) :
    (∫⁻ y, w.piece D x y * ENNReal.ofReal (f (pin D.pins x y)) ∂Raw.base Λ (∀ i, A i)) =
    ∫⁻ y, v.piece D x y * ENNReal.ofReal (f (pin D.pins x y)) ∂Raw.base Λ (∀ i, A i) := by
  have hs : Measurable (pin D.pins x) :=
    (Raw.measurable_pin _).comp (measurable_const.prodMk measurable_id)
  have hm (a : Weight Λ (∀ i, A i)) :
      Measurable fun y => a.piece D x y * ENNReal.ofReal (f (pin D.pins x y)) :=
    ((a.measurable_piece D).comp measurable_prodMk_left).mul (hf.measurable.comp hs).ennreal_ofReal
  rw [Raw.base,lintegral_prod _ (hm w).aemeasurable,lintegral_prod _ (hm v).aemeasurable]
  refine lintegral_congr fun η => ?_
  simp only [lintegral_count,tsum_fintype]
  rw [weighted hw hp hf,weighted hv hp hf]
  exact congrArg ENNReal.ofReal (Ordered.local_change h.level h.left h.right
    (h.same _) (local_charge hd hu he _))

theorem Change.mass (x : Draw Λ (∀ i, A i)) : w.mass D x = v.mass D x := by
  have hc : Bounded (fun _ : Draw Λ (∀ i, A i) => (1:ℝ)) :=
    ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  simpa only [Weight.mass,ENNReal.ofReal_one,mul_one] using
    h.sum hw hv hp hu hd hc (fun _ _ _ _ => rfl) x

theorem Change.posterior (hf : Bounded f) (he : Local P f) (x : Draw Λ (∀ i, A i)) :
    (∫ y, f y ∂w.posterior D x) = ∫ y, f y ∂v.posterior D x := by
  have eq (a : Weight Λ (∀ i, A i)) : (∫ y, f y ∂a.posterior D x) =
      ((a.mass D x)⁻¹ * ∫⁻ y, a.piece D x y * ENNReal.ofReal (f (pin D.pins x y))
        ∂Raw.base Λ (∀ i, A i)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf.lower) hf.measurable.aestronglyMeasurable,
      a.read D hf.measurable.ennreal_ofReal x]
    unfold Weight.chance
    simp_rw [mul_assoc]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (a.mass_pos D x).ne')]
  rw [eq w,eq v,h.mass hw hv hp hu hd,h.sum hw hv hp hu hd hf he]

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
