module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Disclosure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit.Finite

/-! The conditional product agrees with the observation on the
joint right and base record, including null rows. Its variation
therefore pays for arbitrary further right observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open WordJet.Shield
open UniqueCFT.Report (Law)
open Finset
open scoped Classical

variable {B U V Z : Type} [Fintype B] [Fintype U] [Fintype V] [Fintype Z]
    {q r : B × U × V → ℝ} (P : B → V → Law Z) {δ : ℝ}

open Recovery.Layer.Band (observed separate)
open Chain.Scale.Report.Gain.Carrier (separate_atom)
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x : Ω → U} {z : Ω → V} {R : Ω → B}

omit [Fintype B] [Fintype V] [Nonempty U] [Nonempty V] in
private theorem right_sum (ν : Measure (B × U × V)) [IsFiniteMeasure ν] (b : B) (v : V) :
    ∑ u, ν.real {(b,u,v)} = ν.real ({b} ×ˢ (Set.univ ×ˢ {v})) := by
  let g := fun u : U => (b,u,v)
  have hi : Function.Injective g := fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1
  have he : (↑(univ.image g) : Set (B × U × V)) = {b} ×ˢ (Set.univ ×ˢ {v}) := by
    ext ⟨a,u,w⟩
    simp [g,eq_comm]
  rw [← he,← sum_measureReal_singleton,sum_image hi.injOn]

theorem marginal (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (b : B) (v : V) :
    ∑ u, (observed μ x z R).real {(b,u,v)} =
      ∑ u, (separate μ x z R).real {(b,u,v)} := by
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have : IsFiniteMeasure (observed μ x z R) := by unfold observed; infer_instance
  have : IsFiniteMeasure (separate μ x z R) := by unfold separate; infer_instance
  have he : (observed μ x z R).real ({b} ×ˢ (Set.univ ×ˢ {v})) =
      (μ.map (fun ω => (R ω,z ω))).real {(b,v)} := by
    rw [observed,map_measureReal_apply (hR.prodMk (hx.prodMk hz)) (by measurability),
      map_measureReal_apply (hR.prodMk hz) (measurableSet_singleton _)]
    congr 1
    ext
    simp
  rw [right_sum,right_sum,he,← compProd_map_condDistrib hR.aemeasurable hz.aemeasurable,
    ← Set.singleton_prod_singleton,separate,
    Recovery.Layer.Band.mass _ _ _ (measurableSet_singleton _),
    Recovery.Layer.Band.mass _ _ _ (by measurability),Kernel.prod_apply,measureReal_prod_prod,
    probReal_univ,one_mul]

theorem extended_mix (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (he : Stress.Fixed.Gap.Report.error μ x z R ≤ δ) :
    mix univ (extend P (fun y => (observed μ x z R).real {y})) label exchange (4*(2*δ)) := by
  have hp : Preserved univ Prod.fst Ring.swap (fun w => (separate μ x z R).real {w}) := by
    rintro ⟨i,u,v⟩ _ ⟨j,a,b⟩ _ h
    change i = j at h
    subst j
    simp only [Ring.swap,separate_atom μ hx hz hR,div_eq_mul_inv]
    ac_rfl
  exact disclosure P (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
    (marginal μ hx hz hR) hp
    ((Chain.Scale.Report.Gain.Carrier.variation μ hx hz hR).trans
      (mul_le_mul_of_nonneg_left he zero_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
